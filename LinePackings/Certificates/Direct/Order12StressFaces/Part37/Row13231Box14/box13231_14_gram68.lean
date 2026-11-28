module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram54_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_14_gram68_run0 : Option (Grid 12) := box13231_14_gram68_run0Rows.map Grid.ofRows
private theorem box13231_14_gram68_run0_eq : (box13231_14_gram54_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_14_gram68_run0 := by decide +kernel

private theorem box13231_14_gram68_run : box13231_14_gram54_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_14_gram68_run0 :=
  box13231_14_gram68_run0_eq

private def box13231_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram68_run0 0 0 3 4 (92612717514093) false).map Grid.toRows)
private def box13231_14_gram68_left : Option (Grid 12) := box13231_14_gram68_leftRows.map Grid.ofRows
private theorem box13231_14_gram68_left_eq : splitChild? row13231Orientation.signs box13231_14_gram68_run0 0 0 3 4 (92612717514093) false = box13231_14_gram68_left := by decide +kernel

private def box13231_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram68_run0 0 0 3 4 (92612717514093) true).map Grid.toRows)
private def box13231_14_gram68_right : Option (Grid 12) := box13231_14_gram68_rightRows.map Grid.ofRows
private theorem box13231_14_gram68_right_eq : splitChild? row13231Orientation.signs box13231_14_gram68_run0 0 0 3 4 (92612717514093) true = box13231_14_gram68_right := by decide +kernel

private def box13231_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram68_left.bind (run row13231Orientation.signs 5 0xb0414210b1a790414031))).map Grid.toRows)
private def box13231_14_gram69_run0 : Option (Grid 12) := box13231_14_gram69_run0Rows.map Grid.ofRows
private theorem box13231_14_gram69_run0_eq : (box13231_14_gram68_left.bind (run row13231Orientation.signs 5 0xb0414210b1a790414031)) = box13231_14_gram69_run0 := by decide +kernel

private theorem box13231_14_gram69_run : box13231_14_gram68_left.bind (run row13231Orientation.signs 5 0xb0414210b1a790414031) = box13231_14_gram69_run0 :=
  box13231_14_gram69_run0_eq

private def box13231_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram69_run0 0 0 4 7 (-82548382691981) false).map Grid.toRows)
private def box13231_14_gram69_left : Option (Grid 12) := box13231_14_gram69_leftRows.map Grid.ofRows
private theorem box13231_14_gram69_left_eq : splitChild? row13231Orientation.signs box13231_14_gram69_run0 0 0 4 7 (-82548382691981) false = box13231_14_gram69_left := by decide +kernel

private def box13231_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram69_run0 0 0 4 7 (-82548382691981) true).map Grid.toRows)
private def box13231_14_gram69_right : Option (Grid 12) := box13231_14_gram69_rightRows.map Grid.ofRows
private theorem box13231_14_gram69_right_eq : splitChild? row13231Orientation.signs box13231_14_gram69_run0 0 0 4 7 (-82548382691981) true = box13231_14_gram69_right := by decide +kernel

private def box13231_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram69_left.bind (run row13231Orientation.signs 26 0x21303240421021303240421021303240421021303240421021303240a296b9a4b6a4a97442b3a9b76497a3b4ba74b974b3748473))).map Grid.toRows)
private def box13231_14_gram70_run0 : Option (Grid 12) := box13231_14_gram70_run0Rows.map Grid.ofRows
private theorem box13231_14_gram70_run0_eq : (box13231_14_gram69_left.bind (run row13231Orientation.signs 26 0x21303240421021303240421021303240421021303240421021303240a296b9a4b6a4a97442b3a9b76497a3b4ba74b974b3748473)) = box13231_14_gram70_run0 := by decide +kernel

private theorem box13231_14_gram70_run : box13231_14_gram69_left.bind (run row13231Orientation.signs 26 0x21303240421021303240421021303240421021303240421021303240a296b9a4b6a4a97442b3a9b76497a3b4ba74b974b3748473) = box13231_14_gram70_run0 :=
  box13231_14_gram70_run0_eq

private def box13231_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram70_run0 0 0 3 4 (81973658304862) false).map Grid.toRows)
private def box13231_14_gram70_left : Option (Grid 12) := box13231_14_gram70_leftRows.map Grid.ofRows
private theorem box13231_14_gram70_left_eq : splitChild? row13231Orientation.signs box13231_14_gram70_run0 0 0 3 4 (81973658304862) false = box13231_14_gram70_left := by decide +kernel

private def box13231_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram70_run0 0 0 3 4 (81973658304862) true).map Grid.toRows)
private def box13231_14_gram70_right : Option (Grid 12) := box13231_14_gram70_rightRows.map Grid.ofRows
private theorem box13231_14_gram70_right_eq : splitChild? row13231Orientation.signs box13231_14_gram70_run0 0 0 3 4 (81973658304862) true = box13231_14_gram70_right := by decide +kernel

private def box13231_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram70_left.bind (run row13231Orientation.signs 29 0x32baa296b25392b032a0a29692b3b25332a0b250a296908480435043927172a07230a0b49384a3749174b074907454b384737143b04370434031))).map Grid.toRows)
private def box13231_14_gram71_run0 : Option (Grid 12) := box13231_14_gram71_run0Rows.map Grid.ofRows
private theorem box13231_14_gram71_run0_eq : (box13231_14_gram70_left.bind (run row13231Orientation.signs 29 0x32baa296b25392b032a0a29692b3b25332a0b250a296908480435043927172a07230a0b49384a3749174b074907454b384737143b04370434031)) = box13231_14_gram71_run0 := by decide +kernel

private theorem box13231_14_gram71_run : box13231_14_gram70_left.bind (run row13231Orientation.signs 29 0x32baa296b25392b032a0a29692b3b25332a0b250a296908480435043927172a07230a0b49384a3749174b074907454b384737143b04370434031) = box13231_14_gram71_run0 :=
  box13231_14_gram71_run0_eq

def box13231_14_gram71 : Tree 12 := .close 29 0x32baa296b25392b032a0a29692b3b25332a0b250a296908480435043927172a07230a0b49384a3749174b074907454b384737143b04370434031
private theorem box13231_14_gram71_checked : box13231_14_gram71.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram71_run (by decide +kernel)

private def box13231_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram70_right.bind (run row13231Orientation.signs 32 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a642a690a6a296908480439271423172a03240a23072302130421060b990a6a0b493849084b374a3749174b074907442b384737143b04380437043403132404210))).map Grid.toRows)
private def box13231_14_gram72_run0 : Option (Grid 12) := box13231_14_gram72_run0Rows.map Grid.ofRows
private theorem box13231_14_gram72_run0_eq : (box13231_14_gram70_right.bind (run row13231Orientation.signs 32 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a642a690a6a296908480439271423172a03240a23072302130421060b990a6a0b493849084b374a3749174b074907442b384737143b04380437043403132404210)) = box13231_14_gram72_run0 := by decide +kernel

private def box13231_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram72_run0.bind (run row13231Orientation.signs 14 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a6))).map Grid.toRows)
private def box13231_14_gram72_run32 : Option (Grid 12) := box13231_14_gram72_run32Rows.map Grid.ofRows
private theorem box13231_14_gram72_run32_eq : (box13231_14_gram72_run0.bind (run row13231Orientation.signs 14 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a6)) = box13231_14_gram72_run32 := by decide +kernel

private theorem box13231_14_gram72_run : box13231_14_gram70_right.bind (run row13231Orientation.signs 46 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a642a690a6a296908480439271423172a03240a23072302130421060b990a6a0b493849084b374a3749174b074907442b384737143b04380437043403132404210) = box13231_14_gram72_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a642a690a6a296908480439271423172a03240a23072302130421060b990a6a0b493849084b374a3749174b074907442b384737143b04380437043403132404210 box13231_14_gram72_run0_eq (box13231_14_gram72_run32_eq)

def box13231_14_gram72 : Tree 12 := .close 46 0x321032ba219792a6a29632b5a2b392b3b253b243b2907240324092a642a690a6a296908480439271423172a03240a23072302130421060b990a6a0b493849084b374a3749174b074907442b384737143b04380437043403132404210
private theorem box13231_14_gram72_checked : box13231_14_gram72.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram72_run (by decide +kernel)

def box13231_14_gram70 : Tree 12 := .split 26 0x21303240421021303240421021303240421021303240421021303240a296b9a4b6a4a97442b3a9b76497a3b4ba74b974b3748473 3 4 (81973658304862) box13231_14_gram71 box13231_14_gram72
private theorem box13231_14_gram70_checked : box13231_14_gram70.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram70_run box13231_14_gram70_left_eq box13231_14_gram70_right_eq box13231_14_gram71_checked box13231_14_gram72_checked

private def box13231_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram69_right.bind (run row13231Orientation.signs 11 0x3240421021303240b9a4a97442b3a9b7a3b4ba74b374))).map Grid.toRows)
private def box13231_14_gram73_run0 : Option (Grid 12) := box13231_14_gram73_run0Rows.map Grid.ofRows
private theorem box13231_14_gram73_run0_eq : (box13231_14_gram69_right.bind (run row13231Orientation.signs 11 0x3240421021303240b9a4a97442b3a9b7a3b4ba74b374)) = box13231_14_gram73_run0 := by decide +kernel

private theorem box13231_14_gram73_run : box13231_14_gram69_right.bind (run row13231Orientation.signs 11 0x3240421021303240b9a4a97442b3a9b7a3b4ba74b374) = box13231_14_gram73_run0 :=
  box13231_14_gram73_run0_eq

private def box13231_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram73_run0 0 0 3 4 (81973658304862) false).map Grid.toRows)
private def box13231_14_gram73_left : Option (Grid 12) := box13231_14_gram73_leftRows.map Grid.ofRows
private theorem box13231_14_gram73_left_eq : splitChild? row13231Orientation.signs box13231_14_gram73_run0 0 0 3 4 (81973658304862) false = box13231_14_gram73_left := by decide +kernel

private def box13231_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram73_run0 0 0 3 4 (81973658304862) true).map Grid.toRows)
private def box13231_14_gram73_right : Option (Grid 12) := box13231_14_gram73_rightRows.map Grid.ofRows
private theorem box13231_14_gram73_right_eq : splitChild? row13231Orientation.signs box13231_14_gram73_run0 0 0 3 4 (81973658304862) true = box13231_14_gram73_right := by decide +kernel

private def box13231_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram73_left.bind (run row13231Orientation.signs 26 0x32baa29692b3b25332a0b250a29650439271723021307285a0b475849384b374a3749174b07454b384737143b043704340313240))).map Grid.toRows)
private def box13231_14_gram74_run0 : Option (Grid 12) := box13231_14_gram74_run0Rows.map Grid.ofRows
private theorem box13231_14_gram74_run0_eq : (box13231_14_gram73_left.bind (run row13231Orientation.signs 26 0x32baa29692b3b25332a0b250a29650439271723021307285a0b475849384b374a3749174b07454b384737143b043704340313240)) = box13231_14_gram74_run0 := by decide +kernel

private theorem box13231_14_gram74_run : box13231_14_gram73_left.bind (run row13231Orientation.signs 26 0x32baa29692b3b25332a0b250a29650439271723021307285a0b475849384b374a3749174b07454b384737143b043704340313240) = box13231_14_gram74_run0 :=
  box13231_14_gram74_run0_eq

def box13231_14_gram74 : Tree 12 := .close 26 0x32baa29692b3b25332a0b250a29650439271723021307285a0b475849384b374a3749174b07454b384737143b043704340313240
private theorem box13231_14_gram74_checked : box13231_14_gram74.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram74_run (by decide +kernel)

private def box13231_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram73_right.bind (run row13231Orientation.signs 25 0xa352a532324042a6a296a5b392b3b253b24342313240a230421064a8a0b49384b374a374b07442b38473b043704340312130))).map Grid.toRows)
private def box13231_14_gram75_run0 : Option (Grid 12) := box13231_14_gram75_run0Rows.map Grid.ofRows
private theorem box13231_14_gram75_run0_eq : (box13231_14_gram73_right.bind (run row13231Orientation.signs 25 0xa352a532324042a6a296a5b392b3b253b24342313240a230421064a8a0b49384b374a374b07442b38473b043704340312130)) = box13231_14_gram75_run0 := by decide +kernel

private theorem box13231_14_gram75_run : box13231_14_gram73_right.bind (run row13231Orientation.signs 25 0xa352a532324042a6a296a5b392b3b253b24342313240a230421064a8a0b49384b374a374b07442b38473b043704340312130) = box13231_14_gram75_run0 :=
  box13231_14_gram75_run0_eq

def box13231_14_gram75 : Tree 12 := .close 25 0xa352a532324042a6a296a5b392b3b253b24342313240a230421064a8a0b49384b374a374b07442b38473b043704340312130
private theorem box13231_14_gram75_checked : box13231_14_gram75.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram75_run (by decide +kernel)

def box13231_14_gram73 : Tree 12 := .split 11 0x3240421021303240b9a4a97442b3a9b7a3b4ba74b374 3 4 (81973658304862) box13231_14_gram74 box13231_14_gram75
private theorem box13231_14_gram73_checked : box13231_14_gram73.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram73_run box13231_14_gram73_left_eq box13231_14_gram73_right_eq box13231_14_gram74_checked box13231_14_gram75_checked

def box13231_14_gram69 : Tree 12 := .split 5 0xb0414210b1a790414031 4 7 (-82548382691981) box13231_14_gram70 box13231_14_gram73
private theorem box13231_14_gram69_checked : box13231_14_gram69.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram69_run box13231_14_gram69_left_eq box13231_14_gram69_right_eq box13231_14_gram70_checked box13231_14_gram73_checked

private def box13231_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram68_right.bind (run row13231Orientation.signs 32 0x70838473324042314031213043104031324043104231403132402130423132402130431042314031b240324021304310804342314031324021304310403132404310421042b38473b04390414031))).map Grid.toRows)
private def box13231_14_gram76_run0 : Option (Grid 12) := box13231_14_gram76_run0Rows.map Grid.ofRows
private theorem box13231_14_gram76_run0_eq : (box13231_14_gram68_right.bind (run row13231Orientation.signs 32 0x70838473324042314031213043104031324043104231403132402130423132402130431042314031b240324021304310804342314031324021304310403132404310421042b38473b04390414031)) = box13231_14_gram76_run0 := by decide +kernel

private def box13231_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram76_run0.bind (run row13231Orientation.signs 7 0x7083847332404231403121304310))).map Grid.toRows)
private def box13231_14_gram76_run32 : Option (Grid 12) := box13231_14_gram76_run32Rows.map Grid.ofRows
private theorem box13231_14_gram76_run32_eq : (box13231_14_gram76_run0.bind (run row13231Orientation.signs 7 0x7083847332404231403121304310)) = box13231_14_gram76_run32 := by decide +kernel

private theorem box13231_14_gram76_run : box13231_14_gram68_right.bind (run row13231Orientation.signs 39 0x70838473324042314031213043104031324043104231403132402130423132402130431042314031b240324021304310804342314031324021304310403132404310421042b38473b04390414031) = box13231_14_gram76_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x70838473324042314031213043104031324043104231403132402130423132402130431042314031b240324021304310804342314031324021304310403132404310421042b38473b04390414031 box13231_14_gram76_run0_eq (box13231_14_gram76_run32_eq)

private def box13231_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram76_run32 0 0 4 7 (-82548382691981) false).map Grid.toRows)
private def box13231_14_gram76_left : Option (Grid 12) := box13231_14_gram76_leftRows.map Grid.ofRows
private theorem box13231_14_gram76_left_eq : splitChild? row13231Orientation.signs box13231_14_gram76_run32 0 0 4 7 (-82548382691981) false = box13231_14_gram76_left := by decide +kernel

private def box13231_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram76_run32 0 0 4 7 (-82548382691981) true).map Grid.toRows)
private def box13231_14_gram76_right : Option (Grid 12) := box13231_14_gram76_rightRows.map Grid.ofRows
private theorem box13231_14_gram76_right_eq : splitChild? row13231Orientation.signs box13231_14_gram76_run32 0 0 4 7 (-82548382691981) true = box13231_14_gram76_right := by decide +kernel

private def box13231_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram76_left.bind (run row13231Orientation.signs 32 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490b29092a6a29490b2b840324072b992a6b9a4a974a2307230a9b7b1a7a0b4ba74b974a374b1749174b07490747083b253b04380437043b0424231403121304310))).map Grid.toRows)
private def box13231_14_gram77_run0 : Option (Grid 12) := box13231_14_gram77_run0Rows.map Grid.ofRows
private theorem box13231_14_gram77_run0_eq : (box13231_14_gram76_left.bind (run row13231Orientation.signs 32 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490b29092a6a29490b2b840324072b992a6b9a4a974a2307230a9b7b1a7a0b4ba74b974a374b1749174b07490747083b253b04380437043b0424231403121304310)) = box13231_14_gram77_run0 := by decide +kernel

private def box13231_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram77_run0.bind (run row13231Orientation.signs 16 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490))).map Grid.toRows)
private def box13231_14_gram77_run32 : Option (Grid 12) := box13231_14_gram77_run32Rows.map Grid.ofRows
private theorem box13231_14_gram77_run32_eq : (box13231_14_gram77_run0.bind (run row13231Orientation.signs 16 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490)) = box13231_14_gram77_run32 := by decide +kernel

private theorem box13231_14_gram77_run : box13231_14_gram76_left.bind (run row13231Orientation.signs 48 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490b29092a6a29490b2b840324072b992a6b9a4a974a2307230a9b7b1a7a0b4ba74b974a374b1749174b07490747083b253b04380437043b0424231403121304310) = box13231_14_gram77_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490b29092a6a29490b2b840324072b992a6b9a4a974a2307230a9b7b1a7a0b4ba74b974a374b1749174b07490747083b253b04380437043b0424231403121304310 box13231_14_gram77_run0_eq (box13231_14_gram77_run32_eq)

def box13231_14_gram77 : Tree 12 := .close 48 0x321032b92197b38792a6a29672b4a2947294b87442b3b25391b292b0b8908490b29092a6a29490b2b840324072b992a6b9a4a974a2307230a9b7b1a7a0b4ba74b974a374b1749174b07490747083b253b04380437043b0424231403121304310
private theorem box13231_14_gram77_checked : box13231_14_gram77.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram77_run (by decide +kernel)

private def box13231_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram76_right.bind (run row13231Orientation.signs 30 0x72a17291972172402130321072b9219792a642a6a296b9a4a97492717240a2307230a9b772b4a0b4ba74a374a1749174b074b2537143b0437043b042))).map Grid.toRows)
private def box13231_14_gram78_run0 : Option (Grid 12) := box13231_14_gram78_run0Rows.map Grid.ofRows
private theorem box13231_14_gram78_run0_eq : (box13231_14_gram76_right.bind (run row13231Orientation.signs 30 0x72a17291972172402130321072b9219792a642a6a296b9a4a97492717240a2307230a9b772b4a0b4ba74a374a1749174b074b2537143b0437043b042)) = box13231_14_gram78_run0 := by decide +kernel

private theorem box13231_14_gram78_run : box13231_14_gram76_right.bind (run row13231Orientation.signs 30 0x72a17291972172402130321072b9219792a642a6a296b9a4a97492717240a2307230a9b772b4a0b4ba74a374a1749174b074b2537143b0437043b042) = box13231_14_gram78_run0 :=
  box13231_14_gram78_run0_eq

def box13231_14_gram78 : Tree 12 := .close 30 0x72a17291972172402130321072b9219792a642a6a296b9a4a97492717240a2307230a9b772b4a0b4ba74a374a1749174b074b2537143b0437043b042
private theorem box13231_14_gram78_checked : box13231_14_gram78.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram78_run (by decide +kernel)

def box13231_14_gram76 : Tree 12 := .split 39 0x70838473324042314031213043104031324043104231403132402130423132402130431042314031b240324021304310804342314031324021304310403132404310421042b38473b04390414031 4 7 (-82548382691981) box13231_14_gram77 box13231_14_gram78
private theorem box13231_14_gram76_checked : box13231_14_gram76.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram76_run box13231_14_gram76_left_eq box13231_14_gram76_right_eq box13231_14_gram77_checked box13231_14_gram78_checked

def box13231_14_gram68 : Tree 12 := .split 1 0xba74 3 4 (92612717514093) box13231_14_gram69 box13231_14_gram76
theorem box13231_14_gram68_checked : box13231_14_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram68_run box13231_14_gram68_left_eq box13231_14_gram68_right_eq box13231_14_gram69_checked box13231_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

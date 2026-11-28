module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram213_right.bind (run row12112Orientation.signs 4 0x7285756365326132))).map Grid.toRows)
private def box12112_27_gram229_run0 : Option (Grid 12) := box12112_27_gram229_run0Rows.map Grid.ofRows
private theorem box12112_27_gram229_run0_eq : (box12112_27_gram213_right.bind (run row12112Orientation.signs 4 0x7285756365326132)) = box12112_27_gram229_run0 := by decide +kernel

private theorem box12112_27_gram229_run : box12112_27_gram213_right.bind (run row12112Orientation.signs 4 0x7285756365326132) = box12112_27_gram229_run0 :=
  box12112_27_gram229_run0_eq

private def box12112_27_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram229_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram229_left : Option (Grid 12) := box12112_27_gram229_leftRows.map Grid.ofRows
private theorem box12112_27_gram229_left_eq : splitChild? row12112Orientation.signs box12112_27_gram229_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram229_left := by decide +kernel

private def box12112_27_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram229_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram229_right : Option (Grid 12) := box12112_27_gram229_rightRows.map Grid.ofRows
private theorem box12112_27_gram229_right_eq : splitChild? row12112Orientation.signs box12112_27_gram229_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram229_right := by decide +kernel

private def box12112_27_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram229_left.bind (run row12112Orientation.signs 6 0x917271327285753272835082))).map Grid.toRows)
private def box12112_27_gram230_run0 : Option (Grid 12) := box12112_27_gram230_run0Rows.map Grid.ofRows
private theorem box12112_27_gram230_run0_eq : (box12112_27_gram229_left.bind (run row12112Orientation.signs 6 0x917271327285753272835082)) = box12112_27_gram230_run0 := by decide +kernel

private theorem box12112_27_gram230_run : box12112_27_gram229_left.bind (run row12112Orientation.signs 6 0x917271327285753272835082) = box12112_27_gram230_run0 :=
  box12112_27_gram230_run0_eq

private def box12112_27_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram230_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram230_left : Option (Grid 12) := box12112_27_gram230_leftRows.map Grid.ofRows
private theorem box12112_27_gram230_left_eq : splitChild? row12112Orientation.signs box12112_27_gram230_run0 0 0 2 3 (34420791643567) false = box12112_27_gram230_left := by decide +kernel

private def box12112_27_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram230_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram230_right : Option (Grid 12) := box12112_27_gram230_rightRows.map Grid.ofRows
private theorem box12112_27_gram230_right_eq : splitChild? row12112Orientation.signs box12112_27_gram230_run0 0 0 2 3 (34420791643567) true = box12112_27_gram230_right := by decide +kernel

private def box12112_27_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram230_left.bind (run row12112Orientation.signs 6 0xb3767632b165728386522130))).map Grid.toRows)
private def box12112_27_gram231_run0 : Option (Grid 12) := box12112_27_gram231_run0Rows.map Grid.ofRows
private theorem box12112_27_gram231_run0_eq : (box12112_27_gram230_left.bind (run row12112Orientation.signs 6 0xb3767632b165728386522130)) = box12112_27_gram231_run0 := by decide +kernel

private theorem box12112_27_gram231_run : box12112_27_gram230_left.bind (run row12112Orientation.signs 6 0xb3767632b165728386522130) = box12112_27_gram231_run0 :=
  box12112_27_gram231_run0_eq

private def box12112_27_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram231_run0 0 0 3 6 (-8911222923936) false).map Grid.toRows)
private def box12112_27_gram231_left : Option (Grid 12) := box12112_27_gram231_leftRows.map Grid.ofRows
private theorem box12112_27_gram231_left_eq : splitChild? row12112Orientation.signs box12112_27_gram231_run0 0 0 3 6 (-8911222923936) false = box12112_27_gram231_left := by decide +kernel

private def box12112_27_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram231_run0 0 0 3 6 (-8911222923936) true).map Grid.toRows)
private def box12112_27_gram231_right : Option (Grid 12) := box12112_27_gram231_rightRows.map Grid.ofRows
private theorem box12112_27_gram231_right_eq : splitChild? row12112Orientation.signs box12112_27_gram231_run0 0 0 3 6 (-8911222923936) true = box12112_27_gram231_right := by decide +kernel

private def box12112_27_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram231_left.bind (run row12112Orientation.signs 27 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372a05272857563b263506286327632653261326032))).map Grid.toRows)
private def box12112_27_gram232_run0 : Option (Grid 12) := box12112_27_gram232_run0Rows.map Grid.ofRows
private theorem box12112_27_gram232_run0_eq : (box12112_27_gram231_left.bind (run row12112Orientation.signs 27 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372a05272857563b263506286327632653261326032)) = box12112_27_gram232_run0 := by decide +kernel

private theorem box12112_27_gram232_run : box12112_27_gram231_left.bind (run row12112Orientation.signs 27 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372a05272857563b263506286327632653261326032) = box12112_27_gram232_run0 :=
  box12112_27_gram232_run0_eq

private def box12112_27_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram232_run0 0 0 2 8 (-158129701151939) false).map Grid.toRows)
private def box12112_27_gram232_left : Option (Grid 12) := box12112_27_gram232_leftRows.map Grid.ofRows
private theorem box12112_27_gram232_left_eq : splitChild? row12112Orientation.signs box12112_27_gram232_run0 0 0 2 8 (-158129701151939) false = box12112_27_gram232_left := by decide +kernel

private def box12112_27_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram232_run0 0 0 2 8 (-158129701151939) true).map Grid.toRows)
private def box12112_27_gram232_right : Option (Grid 12) := box12112_27_gram232_rightRows.map Grid.ofRows
private theorem box12112_27_gram232_right_eq : splitChild? row12112Orientation.signs box12112_27_gram232_run0 0 0 2 8 (-158129701151939) true = box12112_27_gram232_right := by decide +kernel

private def box12112_27_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram232_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b132a941a15051baa0b8a8b5b1a5a194b563b2635163b063b872b372a172917265327132a0519286a28572857583728351635382508286528632b1328032))).map Grid.toRows)
private def box12112_27_gram233_run0 : Option (Grid 12) := box12112_27_gram233_run0Rows.map Grid.ofRows
private theorem box12112_27_gram233_run0_eq : (box12112_27_gram232_left.bind (run row12112Orientation.signs 32 0xb1a5a194b563b372b132a941a15051baa0b8a8b5b1a5a194b563b2635163b063b872b372a172917265327132a0519286a28572857583728351635382508286528632b1328032)) = box12112_27_gram233_run0 := by decide +kernel

private def box12112_27_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram233_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563))).map Grid.toRows)
private def box12112_27_gram233_run32 : Option (Grid 12) := box12112_27_gram233_run32Rows.map Grid.ofRows
private theorem box12112_27_gram233_run32_eq : (box12112_27_gram233_run0.bind (run row12112Orientation.signs 3 0xb1a5a194b563)) = box12112_27_gram233_run32 := by decide +kernel

private theorem box12112_27_gram233_run : box12112_27_gram232_left.bind (run row12112Orientation.signs 35 0xb1a5a194b563b372b132a941a15051baa0b8a8b5b1a5a194b563b2635163b063b872b372a172917265327132a0519286a28572857583728351635382508286528632b1328032) = box12112_27_gram233_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a5a194b563b372b132a941a15051baa0b8a8b5b1a5a194b563b2635163b063b872b372a172917265327132a0519286a28572857583728351635382508286528632b1328032 box12112_27_gram233_run0_eq (box12112_27_gram233_run32_eq)

def box12112_27_gram233 : Tree 12 := .close 35 0xb1a5a194b563b372b132a941a15051baa0b8a8b5b1a5a194b563b2635163b063b872b372a172917265327132a0519286a28572857583728351635382508286528632b1328032
private theorem box12112_27_gram233_checked : box12112_27_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram232_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram233_run (by decide +kernel)

private def box12112_27_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632))).map Grid.toRows)
private def box12112_27_gram234_run0 : Option (Grid 12) := box12112_27_gram234_run0Rows.map Grid.ofRows
private theorem box12112_27_gram234_run0_eq : (box12112_27_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632)) = box12112_27_gram234_run0 := by decide +kernel

private theorem box12112_27_gram234_run : box12112_27_gram232_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632) = box12112_27_gram234_run0 :=
  box12112_27_gram234_run0_eq

def box12112_27_gram234 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b5635163b872b372b172917292867283816353828632
private theorem box12112_27_gram234_checked : box12112_27_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram234_run (by decide +kernel)

def box12112_27_gram232 : Tree 12 := .split 27 0xa8b5b863b563b263b372b263b372b263b372b263b372b263b372b263b372b263b372a05272857563b263506286327632653261326032 2 8 (-158129701151939) box12112_27_gram233 box12112_27_gram234
private theorem box12112_27_gram232_checked : box12112_27_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram232_run box12112_27_gram232_left_eq box12112_27_gram232_right_eq box12112_27_gram233_checked box12112_27_gram234_checked

private def box12112_27_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372a052b26350628652653261326032))).map Grid.toRows)
private def box12112_27_gram235_run0 : Option (Grid 12) := box12112_27_gram235_run0Rows.map Grid.ofRows
private theorem box12112_27_gram235_run0_eq : (box12112_27_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372a052b26350628652653261326032)) = box12112_27_gram235_run0 := by decide +kernel

private theorem box12112_27_gram235_run : box12112_27_gram231_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372a052b26350628652653261326032) = box12112_27_gram235_run0 :=
  box12112_27_gram235_run0_eq

private def box12112_27_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram235_run0 0 0 2 8 (-158129701151939) false).map Grid.toRows)
private def box12112_27_gram235_left : Option (Grid 12) := box12112_27_gram235_leftRows.map Grid.ofRows
private theorem box12112_27_gram235_left_eq : splitChild? row12112Orientation.signs box12112_27_gram235_run0 0 0 2 8 (-158129701151939) false = box12112_27_gram235_left := by decide +kernel

private def box12112_27_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram235_run0 0 0 2 8 (-158129701151939) true).map Grid.toRows)
private def box12112_27_gram235_right : Option (Grid 12) := box12112_27_gram235_rightRows.map Grid.ofRows
private theorem box12112_27_gram235_right_eq : splitChild? row12112Orientation.signs box12112_27_gram235_run0 0 0 2 8 (-158129701151939) true = box12112_27_gram235_right := by decide +kernel

private def box12112_27_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram235_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b572857283b863b563756381635163b06353825082b37286328032))).map Grid.toRows)
private def box12112_27_gram236_run0 : Option (Grid 12) := box12112_27_gram236_run0Rows.map Grid.ofRows
private theorem box12112_27_gram236_run0_eq : (box12112_27_gram235_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b572857283b863b563756381635163b06353825082b37286328032)) = box12112_27_gram236_run0 := by decide +kernel

private theorem box12112_27_gram236_run : box12112_27_gram235_left.bind (run row12112Orientation.signs 30 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b572857283b863b563756381635163b06353825082b37286328032) = box12112_27_gram236_run0 :=
  box12112_27_gram236_run0_eq

def box12112_27_gram236 : Tree 12 := .close 30 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1327132a150a0b89286a8b572857283b863b563756381635163b06353825082b37286328032
private theorem box12112_27_gram236_checked : box12112_27_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram236_run (by decide +kernel)

private def box12112_27_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram235_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917271329286728381638632))).map Grid.toRows)
private def box12112_27_gram237_run0 : Option (Grid 12) := box12112_27_gram237_run0Rows.map Grid.ofRows
private theorem box12112_27_gram237_run0_eq : (box12112_27_gram235_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917271329286728381638632)) = box12112_27_gram237_run0 := by decide +kernel

private theorem box12112_27_gram237_run : box12112_27_gram235_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917271329286728381638632) = box12112_27_gram237_run0 :=
  box12112_27_gram237_run0_eq

def box12112_27_gram237 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b863b5635163b372b172917271329286728381638632
private theorem box12112_27_gram237_checked : box12112_27_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram237_run (by decide +kernel)

def box12112_27_gram235 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372a052b26350628652653261326032 2 8 (-158129701151939) box12112_27_gram236 box12112_27_gram237
private theorem box12112_27_gram235_checked : box12112_27_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram235_run box12112_27_gram235_left_eq box12112_27_gram235_right_eq box12112_27_gram236_checked box12112_27_gram237_checked

def box12112_27_gram231 : Tree 12 := .split 6 0xb3767632b165728386522130 3 6 (-8911222923936) box12112_27_gram232 box12112_27_gram235
private theorem box12112_27_gram231_checked : box12112_27_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram231_run box12112_27_gram231_left_eq box12112_27_gram231_right_eq box12112_27_gram232_checked box12112_27_gram235_checked

private def box12112_27_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram230_right.bind (run row12112Orientation.signs 32 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a17293629062763275327132703284919271a2515120b38781969286b276a19472839183b863b26353829362865281528632653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_27_gram238_run0 : Option (Grid 12) := box12112_27_gram238_run0Rows.map Grid.ofRows
private theorem box12112_27_gram238_run0_eq : (box12112_27_gram230_right.bind (run row12112Orientation.signs 32 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a17293629062763275327132703284919271a2515120b38781969286b276a19472839183b863b26353829362865281528632653281327132613251328032603292712130)) = box12112_27_gram238_run0 := by decide +kernel

private def box12112_27_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram238_run0.bind (run row12112Orientation.signs 32 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a1729362))).map Grid.toRows)
private def box12112_27_gram238_run32 : Option (Grid 12) := box12112_27_gram238_run32Rows.map Grid.ofRows
private theorem box12112_27_gram238_run32_eq : (box12112_27_gram238_run0.bind (run row12112Orientation.signs 32 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a1729362)) = box12112_27_gram238_run32 := by decide +kernel

private def box12112_27_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram238_run32.bind (run row12112Orientation.signs 17 0x7641762174ba72a461947483718342632163a253b432743264324281a721a3214321))).map Grid.toRows)
private def box12112_27_gram238_run64 : Option (Grid 12) := box12112_27_gram238_run64Rows.map Grid.ofRows
private theorem box12112_27_gram238_run64_eq : (box12112_27_gram238_run32.bind (run row12112Orientation.signs 17 0x7641762174ba72a461947483718342632163a253b432743264324281a721a3214321)) = box12112_27_gram238_run64 := by decide +kernel

private theorem box12112_27_gram238_run : box12112_27_gram230_right.bind (run row12112Orientation.signs 81 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a17293629062763275327132703284919271a2515120b38781969286b276a19472839183b863b26353829362865281528632653281327132613251328032603292712130) = box12112_27_gram238_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a17293629062763275327132703284919271a2515120b38781969286b276a19472839183b863b26353829362865281528632653281327132613251328032603292712130 box12112_27_gram238_run0_eq (run_from_eq row12112Orientation.signs 32 17 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a1729362 box12112_27_gram238_run32_eq (box12112_27_gram238_run64_eq))

def box12112_27_gram238 : Tree 12 := .close 81 0x7641762174ba72a461947483718342632163a253b432743264324281a721a321432174baa3b7b387a38742968196a194619464916481a251a941a7218490b8609183b063b372a17293627132408192719071a251b37672859183b263b372a17293629062763275327132703284919271a2515120b38781969286b276a19472839183b863b26353829362865281528632653281327132613251328032603292712130
private theorem box12112_27_gram238_checked : box12112_27_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram238_run (by decide +kernel)

def box12112_27_gram230 : Tree 12 := .split 6 0x917271327285753272835082 2 3 (34420791643567) box12112_27_gram231 box12112_27_gram238
private theorem box12112_27_gram230_checked : box12112_27_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram230_run box12112_27_gram230_left_eq box12112_27_gram230_right_eq box12112_27_gram231_checked box12112_27_gram238_checked

private def box12112_27_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram229_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b372b263b372b263b372b276816386327632728350828652))).map Grid.toRows)
private def box12112_27_gram239_run0 : Option (Grid 12) := box12112_27_gram239_run0Rows.map Grid.ofRows
private theorem box12112_27_gram239_run0_eq : (box12112_27_gram229_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b372b263b372b263b372b276816386327632728350828652)) = box12112_27_gram239_run0 := by decide +kernel

private theorem box12112_27_gram239_run : box12112_27_gram229_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b372b263b372b263b372b276816386327632728350828652) = box12112_27_gram239_run0 :=
  box12112_27_gram239_run0_eq

private def box12112_27_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram239_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram239_left : Option (Grid 12) := box12112_27_gram239_leftRows.map Grid.ofRows
private theorem box12112_27_gram239_left_eq : splitChild? row12112Orientation.signs box12112_27_gram239_run0 0 0 2 3 (34420791643567) false = box12112_27_gram239_left := by decide +kernel

private def box12112_27_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram239_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram239_right : Option (Grid 12) := box12112_27_gram239_rightRows.map Grid.ofRows
private theorem box12112_27_gram239_right_eq : splitChild? row12112Orientation.signs box12112_27_gram239_run0 0 0 2 3 (34420791643567) true = box12112_27_gram239_right := by decide +kernel

private def box12112_27_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram239_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b832b532b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382b37265328132613250322130))).map Grid.toRows)
private def box12112_27_gram240_run0 : Option (Grid 12) := box12112_27_gram240_run0Rows.map Grid.ofRows
private theorem box12112_27_gram240_run0_eq : (box12112_27_gram239_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a182b832b532b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382b37265328132613250322130)) = box12112_27_gram240_run0 := by decide +kernel

private def box12112_27_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram240_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a4a182))).map Grid.toRows)
private def box12112_27_gram240_run32 : Option (Grid 12) := box12112_27_gram240_run32Rows.map Grid.ofRows
private theorem box12112_27_gram240_run32_eq : (box12112_27_gram240_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a8b5b1a4a182)) = box12112_27_gram240_run32 := by decide +kernel

private theorem box12112_27_gram240_run : box12112_27_gram239_left.bind (run row12112Orientation.signs 37 0x51baa1b8a8b5b1a4a182b832b532b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382b37265328132613250322130) = box12112_27_gram240_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a8b5b1a4a182b832b532b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382b37265328132613250322130 box12112_27_gram240_run0_eq (box12112_27_gram240_run32_eq)

def box12112_27_gram240 : Tree 12 := .close 37 0x51baa1b8a8b5b1a4a182b832b532b432b1324251431054baa2b8a8b5b873b563b263b372b8326532b432513242514051421054ba7283b563b26351635382b37265328132613250322130
private theorem box12112_27_gram240_checked : box12112_27_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram240_run (by decide +kernel)

private def box12112_27_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram239_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a15051baa0b8a8b5b1a5a19491838073b563b263b37293625062b83265325132b03270329271a0b6928672839183b0635382b37293628632b13281327132603292712130))).map Grid.toRows)
private def box12112_27_gram241_run0 : Option (Grid 12) := box12112_27_gram241_run0Rows.map Grid.ofRows
private theorem box12112_27_gram241_run0_eq : (box12112_27_gram239_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a05153215021a15051baa0b8a8b5b1a5a19491838073b563b263b37293625062b83265325132b03270329271a0b6928672839183b0635382b37293628632b13281327132603292712130)) = box12112_27_gram241_run0 := by decide +kernel

private def box12112_27_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram241_run0.bind (run row12112Orientation.signs 8 0xa0525032a2b1a05153215021a15051ba))).map Grid.toRows)
private def box12112_27_gram241_run32 : Option (Grid 12) := box12112_27_gram241_run32Rows.map Grid.ofRows
private theorem box12112_27_gram241_run32_eq : (box12112_27_gram241_run0.bind (run row12112Orientation.signs 8 0xa0525032a2b1a05153215021a15051ba)) = box12112_27_gram241_run32 := by decide +kernel

private theorem box12112_27_gram241_run : box12112_27_gram239_right.bind (run row12112Orientation.signs 40 0xa0525032a2b1a05153215021a15051baa0b8a8b5b1a5a19491838073b563b263b37293625062b83265325132b03270329271a0b6928672839183b0635382b37293628632b13281327132603292712130) = box12112_27_gram241_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa0525032a2b1a05153215021a15051baa0b8a8b5b1a5a19491838073b563b263b37293625062b83265325132b03270329271a0b6928672839183b0635382b37293628632b13281327132603292712130 box12112_27_gram241_run0_eq (box12112_27_gram241_run32_eq)

def box12112_27_gram241 : Tree 12 := .close 40 0xa0525032a2b1a05153215021a15051baa0b8a8b5b1a5a19491838073b563b263b37293625062b83265325132b03270329271a0b6928672839183b0635382b37293628632b13281327132603292712130
private theorem box12112_27_gram241_checked : box12112_27_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram241_run (by decide +kernel)

def box12112_27_gram239 : Tree 12 := .split 16 0xb263b372b263b163b372b263b372b263b372b276816386327632728350828652 2 3 (34420791643567) box12112_27_gram240 box12112_27_gram241
private theorem box12112_27_gram239_checked : box12112_27_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram239_run box12112_27_gram239_left_eq box12112_27_gram239_right_eq box12112_27_gram240_checked box12112_27_gram241_checked

def box12112_27_gram229 : Tree 12 := .split 4 0x7285756365326132 2 8 (-152481891742646) box12112_27_gram230 box12112_27_gram239
theorem box12112_27_gram229_checked : box12112_27_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram213_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram229_run box12112_27_gram229_left_eq box12112_27_gram229_right_eq box12112_27_gram230_checked box12112_27_gram239_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

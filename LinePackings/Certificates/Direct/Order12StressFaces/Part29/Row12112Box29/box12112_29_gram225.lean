module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram225_run : box12112_29_gram211_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram211_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram211_right

private def box12112_29_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram211_right 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram225_left : Option (Grid 12) := box12112_29_gram225_leftRows.map Grid.ofRows
private theorem box12112_29_gram225_left_eq : splitChild? row12112Orientation.signs box12112_29_gram211_right 0 0 2 8 (-153078703905424) false = box12112_29_gram225_left := by decide +kernel

private def box12112_29_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram211_right 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram225_right : Option (Grid 12) := box12112_29_gram225_rightRows.map Grid.ofRows
private theorem box12112_29_gram225_right_eq : splitChild? row12112Orientation.signs box12112_29_gram211_right 0 0 2 8 (-153078703905424) true = box12112_29_gram225_right := by decide +kernel

private def box12112_29_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram225_left.bind (run row12112Orientation.signs 4 0x7285753272835082))).map Grid.toRows)
private def box12112_29_gram226_run0 : Option (Grid 12) := box12112_29_gram226_run0Rows.map Grid.ofRows
private theorem box12112_29_gram226_run0_eq : (box12112_29_gram225_left.bind (run row12112Orientation.signs 4 0x7285753272835082)) = box12112_29_gram226_run0 := by decide +kernel

private theorem box12112_29_gram226_run : box12112_29_gram225_left.bind (run row12112Orientation.signs 4 0x7285753272835082) = box12112_29_gram226_run0 :=
  box12112_29_gram226_run0_eq

private def box12112_29_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram226_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram226_left : Option (Grid 12) := box12112_29_gram226_leftRows.map Grid.ofRows
private theorem box12112_29_gram226_left_eq : splitChild? row12112Orientation.signs box12112_29_gram226_run0 0 0 2 3 (35376218787846) false = box12112_29_gram226_left := by decide +kernel

private def box12112_29_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram226_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram226_right : Option (Grid 12) := box12112_29_gram226_rightRows.map Grid.ofRows
private theorem box12112_29_gram226_right_eq : splitChild? row12112Orientation.signs box12112_29_gram226_run0 0 0 2 3 (35376218787846) true = box12112_29_gram226_right := by decide +kernel

private def box12112_29_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram226_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_29_gram227_run0 : Option (Grid 12) := box12112_29_gram227_run0Rows.map Grid.ofRows
private theorem box12112_29_gram227_run0_eq : (box12112_29_gram226_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_29_gram227_run0 := by decide +kernel

private theorem box12112_29_gram227_run : box12112_29_gram226_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_29_gram227_run0 :=
  box12112_29_gram227_run0_eq

private def box12112_29_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram227_run0 0 0 3 6 (-7985284099849) false).map Grid.toRows)
private def box12112_29_gram227_left : Option (Grid 12) := box12112_29_gram227_leftRows.map Grid.ofRows
private theorem box12112_29_gram227_left_eq : splitChild? row12112Orientation.signs box12112_29_gram227_run0 0 0 3 6 (-7985284099849) false = box12112_29_gram227_left := by decide +kernel

private def box12112_29_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram227_run0 0 0 3 6 (-7985284099849) true).map Grid.toRows)
private def box12112_29_gram227_right : Option (Grid 12) := box12112_29_gram227_rightRows.map Grid.ofRows
private theorem box12112_29_gram227_right_eq : splitChild? row12112Orientation.signs box12112_29_gram227_run0 0 0 3 6 (-7985284099849) true = box12112_29_gram227_right := by decide +kernel

private def box12112_29_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram227_left.bind (run row12112Orientation.signs 19 0xb863b263b372b263b163b372b263b372b263b372b263a052b376768350628632763261326032))).map Grid.toRows)
private def box12112_29_gram228_run0 : Option (Grid 12) := box12112_29_gram228_run0Rows.map Grid.ofRows
private theorem box12112_29_gram228_run0_eq : (box12112_29_gram227_left.bind (run row12112Orientation.signs 19 0xb863b263b372b263b163b372b263b372b263b372b263a052b376768350628632763261326032)) = box12112_29_gram228_run0 := by decide +kernel

private theorem box12112_29_gram228_run : box12112_29_gram227_left.bind (run row12112Orientation.signs 19 0xb863b263b372b263b163b372b263b372b263b372b263a052b376768350628632763261326032) = box12112_29_gram228_run0 :=
  box12112_29_gram228_run0_eq

private def box12112_29_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram228_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram228_left : Option (Grid 12) := box12112_29_gram228_leftRows.map Grid.ofRows
private theorem box12112_29_gram228_left_eq : splitChild? row12112Orientation.signs box12112_29_gram228_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram228_left := by decide +kernel

private def box12112_29_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram228_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram228_right : Option (Grid 12) := box12112_29_gram228_rightRows.map Grid.ofRows
private theorem box12112_29_gram228_right_eq : splitChild? row12112Orientation.signs box12112_29_gram228_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram228_right := by decide +kernel

private def box12112_29_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram228_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a285728575837283b563b263516353825082b372b83286328032))).map Grid.toRows)
private def box12112_29_gram229_run0 : Option (Grid 12) := box12112_29_gram229_run0Rows.map Grid.ofRows
private theorem box12112_29_gram229_run0_eq : (box12112_29_gram228_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a285728575837283b563b263516353825082b372b83286328032)) = box12112_29_gram229_run0 := by decide +kernel

private def box12112_29_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram229_run0.bind (run row12112Orientation.signs 10 0x51baa1b7b1a5a194b563b372a941a721a15051ba))).map Grid.toRows)
private def box12112_29_gram229_run32 : Option (Grid 12) := box12112_29_gram229_run32Rows.map Grid.ofRows
private theorem box12112_29_gram229_run32_eq : (box12112_29_gram229_run0.bind (run row12112Orientation.signs 10 0x51baa1b7b1a5a194b563b372a941a721a15051ba)) = box12112_29_gram229_run32 := by decide +kernel

private theorem box12112_29_gram229_run : box12112_29_gram228_left.bind (run row12112Orientation.signs 42 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a285728575837283b563b263516353825082b372b83286328032) = box12112_29_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a285728575837283b563b263516353825082b372b83286328032 box12112_29_gram229_run0_eq (box12112_29_gram229_run32_eq)

def box12112_29_gram229 : Tree 12 := .close 42 0x51baa1b7b1a5a194b563b372a941a721a15051baa0b8a8b5b1a5a285a194b563b2635163b063b872b372a17291726532b1327132a0519286a8b5a285728575837283b563b263516353825082b372b83286328032
private theorem box12112_29_gram229_checked : box12112_29_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram229_run (by decide +kernel)

private def box12112_29_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram228_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b563b872b37251bab1a5a194b563b263b1635163b37291726532b132713292867283b26381635382b3728632))).map Grid.toRows)
private def box12112_29_gram230_run0 : Option (Grid 12) := box12112_29_gram230_run0Rows.map Grid.ofRows
private theorem box12112_29_gram230_run0_eq : (box12112_29_gram228_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b563b872b37251bab1a5a194b563b263b1635163b37291726532b132713292867283b26381635382b3728632)) = box12112_29_gram230_run0 := by decide +kernel

private theorem box12112_29_gram230_run : box12112_29_gram228_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b563b872b37251bab1a5a194b563b263b1635163b37291726532b132713292867283b26381635382b3728632) = box12112_29_gram230_run0 :=
  box12112_29_gram230_run0_eq

def box12112_29_gram230 : Tree 12 := .close 26 0x51baa1b8a8b5b1a5b563b872b37251bab1a5a194b563b263b1635163b37291726532b132713292867283b26381635382b3728632
private theorem box12112_29_gram230_checked : box12112_29_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram230_run (by decide +kernel)

def box12112_29_gram228 : Tree 12 := .split 19 0xb863b263b372b263b163b372b263b372b263b372b263a052b376768350628632763261326032 2 8 (-158703775689132) box12112_29_gram229 box12112_29_gram230
private theorem box12112_29_gram228_checked : box12112_29_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram228_run box12112_29_gram228_left_eq box12112_29_gram228_right_eq box12112_29_gram229_checked box12112_29_gram230_checked

private def box12112_29_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram227_right.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b37672857563506286527632653261326032))).map Grid.toRows)
private def box12112_29_gram231_run0 : Option (Grid 12) := box12112_29_gram231_run0Rows.map Grid.ofRows
private theorem box12112_29_gram231_run0_eq : (box12112_29_gram227_right.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b37672857563506286527632653261326032)) = box12112_29_gram231_run0 := by decide +kernel

private theorem box12112_29_gram231_run : box12112_29_gram227_right.bind (run row12112Orientation.signs 24 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b37672857563506286527632653261326032) = box12112_29_gram231_run0 :=
  box12112_29_gram231_run0_eq

private def box12112_29_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram231_run0 0 0 2 8 (-158703775689132) false).map Grid.toRows)
private def box12112_29_gram231_left : Option (Grid 12) := box12112_29_gram231_leftRows.map Grid.ofRows
private theorem box12112_29_gram231_left_eq : splitChild? row12112Orientation.signs box12112_29_gram231_run0 0 0 2 8 (-158703775689132) false = box12112_29_gram231_left := by decide +kernel

private def box12112_29_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram231_run0 0 0 2 8 (-158703775689132) true).map Grid.toRows)
private def box12112_29_gram231_right : Option (Grid 12) := box12112_29_gram231_rightRows.map Grid.ofRows
private theorem box12112_29_gram231_right_eq : splitChild? row12112Orientation.signs box12112_29_gram231_run0 0 0 2 8 (-158703775689132) true = box12112_29_gram231_right := by decide +kernel

private def box12112_29_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram231_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b89286a8b5a085728381635163b06353825082b83286328032))).map Grid.toRows)
private def box12112_29_gram232_run0 : Option (Grid 12) := box12112_29_gram232_run0Rows.map Grid.ofRows
private theorem box12112_29_gram232_run0_eq : (box12112_29_gram231_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b89286a8b5a085728381635163b06353825082b83286328032)) = box12112_29_gram232_run0 := by decide +kernel

private theorem box12112_29_gram232_run : box12112_29_gram231_left.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b89286a8b5a085728381635163b06353825082b83286328032) = box12112_29_gram232_run0 :=
  box12112_29_gram232_run0_eq

def box12112_29_gram232 : Tree 12 := .close 26 0x51baa1b8a8b5b1a5a194b563b872b37291726532b1327132a150a0b89286a8b5a085728381635163b06353825082b83286328032
private theorem box12112_29_gram232_checked : box12112_29_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram231_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram232_run (by decide +kernel)

private def box12112_29_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram231_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563b372b132a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b37291726532b13271329286a0857283b26353825082b37280628632))).map Grid.toRows)
private def box12112_29_gram233_run0 : Option (Grid 12) := box12112_29_gram233_run0Rows.map Grid.ofRows
private theorem box12112_29_gram233_run0_eq : (box12112_29_gram231_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563b372b132a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b37291726532b13271329286a0857283b26353825082b37280628632)) = box12112_29_gram233_run0 := by decide +kernel

private theorem box12112_29_gram233_run : box12112_29_gram231_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563b372b132a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b37291726532b13271329286a0857283b26353825082b37280628632) = box12112_29_gram233_run0 :=
  box12112_29_gram233_run0_eq

def box12112_29_gram233 : Tree 12 := .close 31 0x51bab1a5b563b372b132a15051baa0b8a8b5b1a5a194b563b263b1635163b063b872b37291726532b13271329286a0857283b26353825082b37280628632
private theorem box12112_29_gram233_checked : box12112_29_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram231_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram233_run (by decide +kernel)

def box12112_29_gram231 : Tree 12 := .split 24 0xa8b5b863b563b263b372b263b372b263b372b263b163b372b263b372b263b37672857563506286527632653261326032 2 8 (-158703775689132) box12112_29_gram232 box12112_29_gram233
private theorem box12112_29_gram231_checked : box12112_29_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram231_run box12112_29_gram231_left_eq box12112_29_gram231_right_eq box12112_29_gram232_checked box12112_29_gram233_checked

def box12112_29_gram227 : Tree 12 := .split 3 0x865265322130 3 6 (-7985284099849) box12112_29_gram228 box12112_29_gram231
private theorem box12112_29_gram227_checked : box12112_29_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram226_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram227_run box12112_29_gram227_left_eq box12112_29_gram227_right_eq box12112_29_gram228_checked box12112_29_gram231_checked

private def box12112_29_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram226_right.bind (run row12112Orientation.signs 32 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263b063b372a172936271329271a251512081969286b3767285a194768372839183b263936286528152863276327532653281327132613251328032603292712130))).map Grid.toRows)
private def box12112_29_gram234_run0 : Option (Grid 12) := box12112_29_gram234_run0Rows.map Grid.ofRows
private theorem box12112_29_gram234_run0_eq : (box12112_29_gram226_right.bind (run row12112Orientation.signs 32 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263b063b372a172936271329271a251512081969286b3767285a194768372839183b263936286528152863276327532653281327132613251328032603292712130)) = box12112_29_gram234_run0 := by decide +kernel

private def box12112_29_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram234_run0.bind (run row12112Orientation.signs 25 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263))).map Grid.toRows)
private def box12112_29_gram234_run32 : Option (Grid 12) := box12112_29_gram234_run32Rows.map Grid.ofRows
private theorem box12112_29_gram234_run32_eq : (box12112_29_gram234_run0.bind (run row12112Orientation.signs 25 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263)) = box12112_29_gram234_run32 := by decide +kernel

private theorem box12112_29_gram234_run : box12112_29_gram226_right.bind (run row12112Orientation.signs 57 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263b063b372a172936271329271a251512081969286b3767285a194768372839183b263936286528152863276327532653281327132613251328032603292712130) = box12112_29_gram234_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263b063b372a172936271329271a251512081969286b3767285a194768372839183b263936286528152863276327532653281327132613251328032603292712130 box12112_29_gram234_run0_eq (box12112_29_gram234_run32_eq)

def box12112_29_gram234 : Tree 12 := .close 57 0xa271a164a653a253a37264916481a251a721a321a3b7b387a3877285a194b372a17275328491a251a941a721b8609183b263b063b372a172936271329271a251512081969286b3767285a194768372839183b263936286528152863276327532653281327132613251328032603292712130
private theorem box12112_29_gram234_checked : box12112_29_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram234_run (by decide +kernel)

def box12112_29_gram226 : Tree 12 := .split 4 0x7285753272835082 2 3 (35376218787846) box12112_29_gram227 box12112_29_gram234
private theorem box12112_29_gram226_checked : box12112_29_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram225_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram226_run box12112_29_gram226_left_eq box12112_29_gram226_right_eq box12112_29_gram227_checked box12112_29_gram234_checked

private def box12112_29_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram225_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b173b263b372b263b372b263b376763272835082))).map Grid.toRows)
private def box12112_29_gram235_run0 : Option (Grid 12) := box12112_29_gram235_run0Rows.map Grid.ofRows
private theorem box12112_29_gram235_run0_eq : (box12112_29_gram225_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b173b263b372b263b372b263b376763272835082)) = box12112_29_gram235_run0 := by decide +kernel

private theorem box12112_29_gram235_run : box12112_29_gram225_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b173b263b372b263b372b263b376763272835082) = box12112_29_gram235_run0 :=
  box12112_29_gram235_run0_eq

private def box12112_29_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram235_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram235_left : Option (Grid 12) := box12112_29_gram235_leftRows.map Grid.ofRows
private theorem box12112_29_gram235_left_eq : splitChild? row12112Orientation.signs box12112_29_gram235_run0 0 0 2 3 (35376218787846) false = box12112_29_gram235_left := by decide +kernel

private def box12112_29_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram235_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram235_right : Option (Grid 12) := box12112_29_gram235_rightRows.map Grid.ofRows
private theorem box12112_29_gram235_right_eq : splitChild? row12112Orientation.signs box12112_29_gram235_run0 0 0 2 3 (35376218787846) true = box12112_29_gram235_right := by decide +kernel

private def box12112_29_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram235_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b2635163b3726532513242107283b2635382b372613250322130))).map Grid.toRows)
private def box12112_29_gram236_run0 : Option (Grid 12) := box12112_29_gram236_run0Rows.map Grid.ofRows
private theorem box12112_29_gram236_run0_eq : (box12112_29_gram235_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b2635163b3726532513242107283b2635382b372613250322130)) = box12112_29_gram236_run0 := by decide +kernel

private theorem box12112_29_gram236_run : box12112_29_gram235_left.bind (run row12112Orientation.signs 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b2635163b3726532513242107283b2635382b372613250322130) = box12112_29_gram236_run0 :=
  box12112_29_gram236_run0_eq

def box12112_29_gram236 : Tree 12 := .close 27 0x304143b2b372b4324251431054bab263b372b4324251405154bab563b2635163b3726532513242107283b2635382b372613250322130
private theorem box12112_29_gram236_checked : box12112_29_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram236_run (by decide +kernel)

private def box12112_29_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram235_right.bind (run row12112Orientation.signs 32 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b0329271a051a0b69286a19491838673b263a653b372936276327132b0329271928672839183b263b063b37293625062865286326532813271325132603292712130))).map Grid.toRows)
private def box12112_29_gram237_run0 : Option (Grid 12) := box12112_29_gram237_run0Rows.map Grid.ofRows
private theorem box12112_29_gram237_run0_eq : (box12112_29_gram235_right.bind (run row12112Orientation.signs 32 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b0329271a051a0b69286a19491838673b263a653b372936276327132b0329271928672839183b263b063b37293625062865286326532813271325132603292712130)) = box12112_29_gram237_run0 := by decide +kernel

private def box12112_29_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram237_run0.bind (run row12112Orientation.signs 32 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b032))).map Grid.toRows)
private def box12112_29_gram237_run32 : Option (Grid 12) := box12112_29_gram237_run32Rows.map Grid.ofRows
private theorem box12112_29_gram237_run32_eq : (box12112_29_gram237_run0.bind (run row12112Orientation.signs 32 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b032)) = box12112_29_gram237_run32 := by decide +kernel

private def box12112_29_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram237_run32.bind (run row12112Orientation.signs 2 0xb532b5a1))).map Grid.toRows)
private def box12112_29_gram237_run64 : Option (Grid 12) := box12112_29_gram237_run64Rows.map Grid.ofRows
private theorem box12112_29_gram237_run64_eq : (box12112_29_gram237_run32.bind (run row12112Orientation.signs 2 0xb532b5a1)) = box12112_29_gram237_run64 := by decide +kernel

private theorem box12112_29_gram237_run : box12112_29_gram235_right.bind (run row12112Orientation.signs 66 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b0329271a051a0b69286a19491838673b263a653b372936276327132b0329271928672839183b263b063b37293625062865286326532813271325132603292712130) = box12112_29_gram237_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b0329271a051a0b69286a19491838673b263a653b372936276327132b0329271928672839183b263b063b37293625062865286326532813271325132603292712130 box12112_29_gram237_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b032 box12112_29_gram237_run32_eq (box12112_29_gram237_run64_eq))

def box12112_29_gram237 : Tree 12 := .close 66 0xb532b5a1b3215321a15051baa0b8a8b5b1a5a19491839362b832b132b0329271a051a15051baa0b89286a8b5b1a5a1949183b563b263b37293628062b8328632b132b0329271a051a0b69286a19491838673b263a653b372936276327132b0329271928672839183b263b063b37293625062865286326532813271325132603292712130
private theorem box12112_29_gram237_checked : box12112_29_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram235_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram237_run (by decide +kernel)

def box12112_29_gram235 : Tree 12 := .split 16 0xb263b372b263b372b263b372b173b263b372b263b372b263b376763272835082 2 3 (35376218787846) box12112_29_gram236 box12112_29_gram237
private theorem box12112_29_gram235_checked : box12112_29_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram225_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram235_run box12112_29_gram235_left_eq box12112_29_gram235_right_eq box12112_29_gram236_checked box12112_29_gram237_checked

def box12112_29_gram225 : Tree 12 := .split 0 0x0 2 8 (-153078703905424) box12112_29_gram226 box12112_29_gram235
theorem box12112_29_gram225_checked : box12112_29_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram225_run box12112_29_gram225_left_eq box12112_29_gram225_right_eq box12112_29_gram226_checked box12112_29_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

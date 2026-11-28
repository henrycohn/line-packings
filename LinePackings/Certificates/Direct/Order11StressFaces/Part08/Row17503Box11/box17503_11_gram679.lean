module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram678_left.bind (run row17503Orientation.signs 8 0x82a5a385a28591a453a882a5a385a285408184a5a985))).map Grid.toRows)
private def box17503_11_gram679_run0 : Option (Grid 11) := box17503_11_gram679_run0Rows.map Grid.ofRows
private theorem box17503_11_gram679_run0_eq : (box17503_11_gram678_left.bind (run row17503Orientation.signs 8 0x82a5a385a28591a453a882a5a385a285408184a5a985)) = box17503_11_gram679_run0 := by decide +kernel

private def box17503_11_gram679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram679_run0.bind (run row17503Orientation.signs 3 0x82a5a385a285))).map Grid.toRows)
private def box17503_11_gram679_run8 : Option (Grid 11) := box17503_11_gram679_run8Rows.map Grid.ofRows
private theorem box17503_11_gram679_run8_eq : (box17503_11_gram679_run0.bind (run row17503Orientation.signs 3 0x82a5a385a285)) = box17503_11_gram679_run8 := by decide +kernel

private theorem box17503_11_gram679_run : box17503_11_gram678_left.bind (run row17503Orientation.signs 11 0x82a5a385a28591a453a882a5a385a285408184a5a985) = box17503_11_gram679_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a5a385a28591a453a882a5a385a285408184a5a985 box17503_11_gram679_run0_eq (box17503_11_gram679_run8_eq)

private def box17503_11_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram679_run8 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram679_left : Option (Grid 11) := box17503_11_gram679_leftRows.map Grid.ofRows
private theorem box17503_11_gram679_left_eq : splitChild? row17503Orientation.signs box17503_11_gram679_run8 0 0 1 8 (54068895662763) false = box17503_11_gram679_left := by decide +kernel

private def box17503_11_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram679_run8 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram679_right : Option (Grid 11) := box17503_11_gram679_rightRows.map Grid.ofRows
private theorem box17503_11_gram679_right_eq : splitChild? row17503Orientation.signs box17503_11_gram679_run8 0 0 1 8 (54068895662763) true = box17503_11_gram679_right := by decide +kernel

private def box17503_11_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram679_left.bind (run row17503Orientation.signs 8 0xa9804381728190817081904187312180))).map Grid.toRows)
private def box17503_11_gram680_run0 : Option (Grid 11) := box17503_11_gram680_run0Rows.map Grid.ofRows
private theorem box17503_11_gram680_run0_eq : (box17503_11_gram679_left.bind (run row17503Orientation.signs 8 0xa9804381728190817081904187312180)) = box17503_11_gram680_run0 := by decide +kernel

private theorem box17503_11_gram680_run : box17503_11_gram679_left.bind (run row17503Orientation.signs 8 0xa9804381728190817081904187312180) = box17503_11_gram680_run0 :=
  box17503_11_gram680_run0_eq

private def box17503_11_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram680_run0 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram680_left : Option (Grid 11) := box17503_11_gram680_leftRows.map Grid.ofRows
private theorem box17503_11_gram680_left_eq : splitChild? row17503Orientation.signs box17503_11_gram680_run0 0 0 1 10 (174423483979417) false = box17503_11_gram680_left := by decide +kernel

private def box17503_11_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram680_run0 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram680_right : Option (Grid 11) := box17503_11_gram680_rightRows.map Grid.ofRows
private theorem box17503_11_gram680_right_eq : splitChild? row17503Orientation.signs box17503_11_gram680_run0 0 0 1 10 (174423483979417) true = box17503_11_gram680_right := by decide +kernel

private def box17503_11_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram680_left.bind (run row17503Orientation.signs 8 0x908191a48671a980619497819081431091a4408184a192a1a071))).map Grid.toRows)
private def box17503_11_gram681_run0 : Option (Grid 11) := box17503_11_gram681_run0Rows.map Grid.ofRows
private theorem box17503_11_gram681_run0_eq : (box17503_11_gram680_left.bind (run row17503Orientation.signs 8 0x908191a48671a980619497819081431091a4408184a192a1a071)) = box17503_11_gram681_run0 := by decide +kernel

private def box17503_11_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram681_run0.bind (run row17503Orientation.signs 5 0x908191a48671a9806194))).map Grid.toRows)
private def box17503_11_gram681_run8 : Option (Grid 11) := box17503_11_gram681_run8Rows.map Grid.ofRows
private theorem box17503_11_gram681_run8_eq : (box17503_11_gram681_run0.bind (run row17503Orientation.signs 5 0x908191a48671a9806194)) = box17503_11_gram681_run8 := by decide +kernel

private theorem box17503_11_gram681_run : box17503_11_gram680_left.bind (run row17503Orientation.signs 13 0x908191a48671a980619497819081431091a4408184a192a1a071) = box17503_11_gram681_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908191a48671a980619497819081431091a4408184a192a1a071 box17503_11_gram681_run0_eq (box17503_11_gram681_run8_eq)

private def box17503_11_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram681_run8 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram681_left : Option (Grid 11) := box17503_11_gram681_leftRows.map Grid.ofRows
private theorem box17503_11_gram681_left_eq : splitChild? row17503Orientation.signs box17503_11_gram681_run8 0 0 8 10 (-174423483979418) false = box17503_11_gram681_left := by decide +kernel

private def box17503_11_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram681_run8 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram681_right : Option (Grid 11) := box17503_11_gram681_rightRows.map Grid.ofRows
private theorem box17503_11_gram681_right_eq : splitChild? row17503Orientation.signs box17503_11_gram681_run8 0 0 8 10 (-174423483979418) true = box17503_11_gram681_right := by decide +kernel

private def box17503_11_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram681_left.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0421064a991a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_11_gram682_run0 : Option (Grid 11) := box17503_11_gram682_run0Rows.map Grid.ofRows
private theorem box17503_11_gram682_run0_eq : (box17503_11_gram681_left.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0421064a991a891a4a084408184a0a980)) = box17503_11_gram682_run0 := by decide +kernel

private def box17503_11_gram682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram682_run0.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0))).map Grid.toRows)
private def box17503_11_gram682_run8 : Option (Grid 11) := box17503_11_gram682_run8Rows.map Grid.ofRows
private theorem box17503_11_gram682_run8_eq : (box17503_11_gram682_run0.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0)) = box17503_11_gram682_run8 := by decide +kernel

private def box17503_11_gram682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram682_run8.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a285))).map Grid.toRows)
private def box17503_11_gram682_run16 : Option (Grid 11) := box17503_11_gram682_run16Rows.map Grid.ofRows
private theorem box17503_11_gram682_run16_eq : (box17503_11_gram682_run8.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a285)) = box17503_11_gram682_run16 := by decide +kernel

private def box17503_11_gram682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram682_run16.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081))).map Grid.toRows)
private def box17503_11_gram682_run24 : Option (Grid 11) := box17503_11_gram682_run24Rows.map Grid.ofRows
private theorem box17503_11_gram682_run24_eq : (box17503_11_gram682_run16.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28592814081)) = box17503_11_gram682_run24 := by decide +kernel

private def box17503_11_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram682_run24.bind (run row17503Orientation.signs 1 0x8642))).map Grid.toRows)
private def box17503_11_gram682_run32 : Option (Grid 11) := box17503_11_gram682_run32Rows.map Grid.ofRows
private theorem box17503_11_gram682_run32_eq : (box17503_11_gram682_run24.bind (run row17503Orientation.signs 1 0x8642)) = box17503_11_gram682_run32 := by decide +kernel

private theorem box17503_11_gram682_run : box17503_11_gram681_left.bind (run row17503Orientation.signs 33 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0421064a991a891a4a084408184a0a980) = box17503_11_gram682_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0421064a991a891a4a084408184a0a980 box17503_11_gram682_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0 box17503_11_gram682_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a285 box17503_11_gram682_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8642428082408420429682a5a28592814081 box17503_11_gram682_run24_eq (box17503_11_gram682_run32_eq))))

def box17503_11_gram682 : Tree 11 := .close 33 0x8642428082408420429682a5a28592814081867184a0218082406420429682a5a2856194a0846084825442814081927184a0421064a991a891a4a084408184a0a980
private theorem box17503_11_gram682_checked : box17503_11_gram682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram681_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram682_run (by decide +kernel)

private def box17503_11_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram681_right.bind (run row17503Orientation.signs 3 0x612082a5a285))).map Grid.toRows)
private def box17503_11_gram683_run0 : Option (Grid 11) := box17503_11_gram683_run0Rows.map Grid.ofRows
private theorem box17503_11_gram683_run0_eq : (box17503_11_gram681_right.bind (run row17503Orientation.signs 3 0x612082a5a285)) = box17503_11_gram683_run0 := by decide +kernel

private theorem box17503_11_gram683_run : box17503_11_gram681_right.bind (run row17503Orientation.signs 3 0x612082a5a285) = box17503_11_gram683_run0 :=
  box17503_11_gram683_run0_eq

private def box17503_11_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram683_run0 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram683_left : Option (Grid 11) := box17503_11_gram683_leftRows.map Grid.ofRows
private theorem box17503_11_gram683_left_eq : splitChild? row17503Orientation.signs box17503_11_gram683_run0 0 0 1 8 (29851025819508) false = box17503_11_gram683_left := by decide +kernel

private def box17503_11_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram683_run0 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram683_right : Option (Grid 11) := box17503_11_gram683_rightRows.map Grid.ofRows
private theorem box17503_11_gram683_right_eq : splitChild? row17503Orientation.signs box17503_11_gram683_run0 0 0 1 8 (29851025819508) true = box17503_11_gram683_right := by decide +kernel

private def box17503_11_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram683_left.bind (run row17503Orientation.signs 8 0x42966482928142818431218082404310421042966481408186719271804187318431))).map Grid.toRows)
private def box17503_11_gram684_run0 : Option (Grid 11) := box17503_11_gram684_run0Rows.map Grid.ofRows
private theorem box17503_11_gram684_run0_eq : (box17503_11_gram683_left.bind (run row17503Orientation.signs 8 0x42966482928142818431218082404310421042966481408186719271804187318431)) = box17503_11_gram684_run0 := by decide +kernel

private def box17503_11_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram684_run0.bind (run row17503Orientation.signs 8 0x429664829281428184312180824043104210))).map Grid.toRows)
private def box17503_11_gram684_run8 : Option (Grid 11) := box17503_11_gram684_run8Rows.map Grid.ofRows
private theorem box17503_11_gram684_run8_eq : (box17503_11_gram684_run0.bind (run row17503Orientation.signs 8 0x429664829281428184312180824043104210)) = box17503_11_gram684_run8 := by decide +kernel

private def box17503_11_gram684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram684_run8.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_11_gram684_run16 : Option (Grid 11) := box17503_11_gram684_run16Rows.map Grid.ofRows
private theorem box17503_11_gram684_run16_eq : (box17503_11_gram684_run8.bind (run row17503Orientation.signs 1 0x4296)) = box17503_11_gram684_run16 := by decide +kernel

private theorem box17503_11_gram684_run : box17503_11_gram683_left.bind (run row17503Orientation.signs 17 0x42966482928142818431218082404310421042966481408186719271804187318431) = box17503_11_gram684_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x42966482928142818431218082404310421042966481408186719271804187318431 box17503_11_gram684_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x429664829281428184312180824043104210 box17503_11_gram684_run8_eq (box17503_11_gram684_run16_eq))

def box17503_11_gram684 : Tree 11 := .close 17 0x42966482928142818431218082404310421042966481408186719271804187318431
private theorem box17503_11_gram684_checked : box17503_11_gram684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram683_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram684_run (by decide +kernel)

private def box17503_11_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram683_right.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a9802180612043104210608484a19081408180312180))).map Grid.toRows)
private def box17503_11_gram685_run0 : Option (Grid 11) := box17503_11_gram685_run0Rows.map Grid.ofRows
private theorem box17503_11_gram685_run0_eq : (box17503_11_gram683_right.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a9802180612043104210608484a19081408180312180)) = box17503_11_gram685_run0 := by decide +kernel

private def box17503_11_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram685_run0.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a98021806120))).map Grid.toRows)
private def box17503_11_gram685_run8 : Option (Grid 11) := box17503_11_gram685_run8Rows.map Grid.ofRows
private theorem box17503_11_gram685_run8_eq : (box17503_11_gram685_run0.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a98021806120)) = box17503_11_gram685_run8 := by decide +kernel

private def box17503_11_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram685_run8.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a28582549062))).map Grid.toRows)
private def box17503_11_gram685_run16 : Option (Grid 11) := box17503_11_gram685_run16Rows.map Grid.ofRows
private theorem box17503_11_gram685_run16_eq : (box17503_11_gram685_run8.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a28582549062)) = box17503_11_gram685_run16 := by decide +kernel

private def box17503_11_gram685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram685_run16.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a2))).map Grid.toRows)
private def box17503_11_gram685_run24 : Option (Grid 11) := box17503_11_gram685_run24Rows.map Grid.ofRows
private theorem box17503_11_gram685_run24_eq : (box17503_11_gram685_run16.bind (run row17503Orientation.signs 8 0x806260426081408186214280218082408420429682a5a2856194825491a2)) = box17503_11_gram685_run24 := by decide +kernel

private def box17503_11_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram685_run24.bind (run row17503Orientation.signs 7 0x8062604260814081862142802180))).map Grid.toRows)
private def box17503_11_gram685_run32 : Option (Grid 11) := box17503_11_gram685_run32Rows.map Grid.ofRows
private theorem box17503_11_gram685_run32_eq : (box17503_11_gram685_run24.bind (run row17503Orientation.signs 7 0x8062604260814081862142802180)) = box17503_11_gram685_run32 := by decide +kernel

private theorem box17503_11_gram685_run : box17503_11_gram683_right.bind (run row17503Orientation.signs 39 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a9802180612043104210608484a19081408180312180) = box17503_11_gram685_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a9802180612043104210608484a19081408180312180 box17503_11_gram685_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a98021806120 box17503_11_gram685_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a28582549062 box17503_11_gram685_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x806260426081408186214280218082408420429682a5a2856194825491a2 box17503_11_gram685_run24_eq (box17503_11_gram685_run32_eq))))

def box17503_11_gram685 : Tree 11 := .close 39 0x806260426081408186214280218082408420429682a5a2856194825491a264804280918064a982a5a2858254906242814081867192718431a9802180612043104210608484a19081408180312180
private theorem box17503_11_gram685_checked : box17503_11_gram685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram683_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram685_run (by decide +kernel)

def box17503_11_gram683 : Tree 11 := .split 3 0x612082a5a285 1 8 (29851025819508) box17503_11_gram684 box17503_11_gram685
private theorem box17503_11_gram683_checked : box17503_11_gram683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram681_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram683_run box17503_11_gram683_left_eq box17503_11_gram683_right_eq box17503_11_gram684_checked box17503_11_gram685_checked

def box17503_11_gram681 : Tree 11 := .split 13 0x908191a48671a980619497819081431091a4408184a192a1a071 8 10 (-174423483979418) box17503_11_gram682 box17503_11_gram683
private theorem box17503_11_gram681_checked : box17503_11_gram681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram680_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram681_run box17503_11_gram681_left_eq box17503_11_gram681_right_eq box17503_11_gram682_checked box17503_11_gram683_checked

private def box17503_11_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram680_right.bind (run row17503Orientation.signs 8 0x90814081807384a091a470a4408184a0a980807370a49081408184a091a4a071a04140314310))).map Grid.toRows)
private def box17503_11_gram686_run0 : Option (Grid 11) := box17503_11_gram686_run0Rows.map Grid.ofRows
private theorem box17503_11_gram686_run0_eq : (box17503_11_gram680_right.bind (run row17503Orientation.signs 8 0x90814081807384a091a470a4408184a0a980807370a49081408184a091a4a071a04140314310)) = box17503_11_gram686_run0 := by decide +kernel

private def box17503_11_gram686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram686_run0.bind (run row17503Orientation.signs 8 0x90814081807384a091a470a4408184a0a980807370a4))).map Grid.toRows)
private def box17503_11_gram686_run8 : Option (Grid 11) := box17503_11_gram686_run8Rows.map Grid.ofRows
private theorem box17503_11_gram686_run8_eq : (box17503_11_gram686_run0.bind (run row17503Orientation.signs 8 0x90814081807384a091a470a4408184a0a980807370a4)) = box17503_11_gram686_run8 := by decide +kernel

private def box17503_11_gram686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram686_run8.bind (run row17503Orientation.signs 3 0x908140818073))).map Grid.toRows)
private def box17503_11_gram686_run16 : Option (Grid 11) := box17503_11_gram686_run16Rows.map Grid.ofRows
private theorem box17503_11_gram686_run16_eq : (box17503_11_gram686_run8.bind (run row17503Orientation.signs 3 0x908140818073)) = box17503_11_gram686_run16 := by decide +kernel

private theorem box17503_11_gram686_run : box17503_11_gram680_right.bind (run row17503Orientation.signs 19 0x90814081807384a091a470a4408184a0a980807370a49081408184a091a4a071a04140314310) = box17503_11_gram686_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90814081807384a091a470a4408184a0a980807370a49081408184a091a4a071a04140314310 box17503_11_gram686_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90814081807384a091a470a4408184a0a980807370a4 box17503_11_gram686_run8_eq (box17503_11_gram686_run16_eq))

private def box17503_11_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram686_run16 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram686_left : Option (Grid 11) := box17503_11_gram686_leftRows.map Grid.ofRows
private theorem box17503_11_gram686_left_eq : splitChild? row17503Orientation.signs box17503_11_gram686_run16 0 0 8 10 (-174423483979418) false = box17503_11_gram686_left := by decide +kernel

private def box17503_11_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram686_run16 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram686_right : Option (Grid 11) := box17503_11_gram686_rightRows.map Grid.ofRows
private theorem box17503_11_gram686_right_eq : splitChild? row17503Orientation.signs box17503_11_gram686_run16 0 0 8 10 (-174423483979418) true = box17503_11_gram686_right := by decide +kernel

private def box17503_11_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram686_left.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084825442814081a34184a042a0a9802180))).map Grid.toRows)
private def box17503_11_gram687_run0 : Option (Grid 11) := box17503_11_gram687_run0Rows.map Grid.ofRows
private theorem box17503_11_gram687_run0_eq : (box17503_11_gram686_left.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084825442814081a34184a042a0a9802180)) = box17503_11_gram687_run0 := by decide +kernel

private def box17503_11_gram687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram687_run0.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084))).map Grid.toRows)
private def box17503_11_gram687_run8 : Option (Grid 11) := box17503_11_gram687_run8Rows.map Grid.ofRows
private theorem box17503_11_gram687_run8_eq : (box17503_11_gram687_run0.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084)) = box17503_11_gram687_run8 := by decide +kernel

private def box17503_11_gram687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram687_run8.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a8))).map Grid.toRows)
private def box17503_11_gram687_run16 : Option (Grid 11) := box17503_11_gram687_run16Rows.map Grid.ofRows
private theorem box17503_11_gram687_run16_eq : (box17503_11_gram687_run8.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a8)) = box17503_11_gram687_run16 := by decide +kernel

private def box17503_11_gram687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram687_run16.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a0))).map Grid.toRows)
private def box17503_11_gram687_run24 : Option (Grid 11) := box17503_11_gram687_run24Rows.map Grid.ofRows
private theorem box17503_11_gram687_run24_eq : (box17503_11_gram687_run16.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a0)) = box17503_11_gram687_run24 := by decide +kernel

private def box17503_11_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram687_run24.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a461946094))).map Grid.toRows)
private def box17503_11_gram687_run32 : Option (Grid 11) := box17503_11_gram687_run32Rows.map Grid.ofRows
private theorem box17503_11_gram687_run32_eq : (box17503_11_gram687_run24.bind (run row17503Orientation.signs 8 0x862121808240612021a9429682a5a28591a461946094)) = box17503_11_gram687_run32 := by decide +kernel

private def box17503_11_gram687_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram687_run32.bind (run row17503Orientation.signs 3 0x862121808240))).map Grid.toRows)
private def box17503_11_gram687_run40 : Option (Grid 11) := box17503_11_gram687_run40Rows.map Grid.ofRows
private theorem box17503_11_gram687_run40_eq : (box17503_11_gram687_run32.bind (run row17503Orientation.signs 3 0x862121808240)) = box17503_11_gram687_run40 := by decide +kernel

private theorem box17503_11_gram687_run : box17503_11_gram686_left.bind (run row17503Orientation.signs 43 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084825442814081a34184a042a0a9802180) = box17503_11_gram687_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084825442814081a34184a042a0a9802180 box17503_11_gram687_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084 box17503_11_gram687_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a8 box17503_11_gram687_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a0 box17503_11_gram687_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x862121808240612021a9429682a5a28591a461946094 box17503_11_gram687_run32_eq (box17503_11_gram687_run40_eq)))))

def box17503_11_gram687 : Tree 11 := .close 43 0x862121808240612021a9429682a5a28591a4619460946084825454a380734081867184a054a092a0a98042802180431064a953a891a890a882a5a385a28591a490a470a4a084825442814081a34184a042a0a9802180
private theorem box17503_11_gram687_checked : box17503_11_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram686_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram687_run (by decide +kernel)

private def box17503_11_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram686_right.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4807370814081a34184a042a0a28570a4))).map Grid.toRows)
private def box17503_11_gram688_run0 : Option (Grid 11) := box17503_11_gram688_run0Rows.map Grid.ofRows
private theorem box17503_11_gram688_run0_eq : (box17503_11_gram686_right.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4807370814081a34184a042a0a28570a4)) = box17503_11_gram688_run0 := by decide +kernel

private def box17503_11_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_run0.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4))).map Grid.toRows)
private def box17503_11_gram688_run8 : Option (Grid 11) := box17503_11_gram688_run8Rows.map Grid.ofRows
private theorem box17503_11_gram688_run8_eq : (box17503_11_gram688_run0.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4)) = box17503_11_gram688_run8 := by decide +kernel

private def box17503_11_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_run8.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4))).map Grid.toRows)
private def box17503_11_gram688_run16 : Option (Grid 11) := box17503_11_gram688_run16Rows.map Grid.ofRows
private theorem box17503_11_gram688_run16_eq : (box17503_11_gram688_run8.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4)) = box17503_11_gram688_run16 := by decide +kernel

private def box17503_11_gram688_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_run16.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a341))).map Grid.toRows)
private def box17503_11_gram688_run24 : Option (Grid 11) := box17503_11_gram688_run24Rows.map Grid.ofRows
private theorem box17503_11_gram688_run24_eq : (box17503_11_gram688_run16.bind (run row17503Orientation.signs 8 0x82a5619487a38073a25390814081a071a341)) = box17503_11_gram688_run24 := by decide +kernel

private def box17503_11_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_run24.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_11_gram688_run32 : Option (Grid 11) := box17503_11_gram688_run32Rows.map Grid.ofRows
private theorem box17503_11_gram688_run32_eq : (box17503_11_gram688_run24.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_11_gram688_run32 := by decide +kernel

private theorem box17503_11_gram688_run : box17503_11_gram686_right.bind (run row17503Orientation.signs 33 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4807370814081a34184a042a0a28570a4) = box17503_11_gram688_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4807370814081a34184a042a0a28570a4 box17503_11_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4 box17503_11_gram688_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4 box17503_11_gram688_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x82a5619487a38073a25390814081a071a341 box17503_11_gram688_run24_eq (box17503_11_gram688_run32_eq))))

private def box17503_11_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram688_run32 0 0 1 8 (29851025819508) false).map Grid.toRows)
private def box17503_11_gram688_left : Option (Grid 11) := box17503_11_gram688_leftRows.map Grid.ofRows
private theorem box17503_11_gram688_left_eq : splitChild? row17503Orientation.signs box17503_11_gram688_run32 0 0 1 8 (29851025819508) false = box17503_11_gram688_left := by decide +kernel

private def box17503_11_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram688_run32 0 0 1 8 (29851025819508) true).map Grid.toRows)
private def box17503_11_gram688_right : Option (Grid 11) := box17503_11_gram688_rightRows.map Grid.ofRows
private theorem box17503_11_gram688_right_eq : splitChild? row17503Orientation.signs box17503_11_gram688_run32 0 0 1 8 (29851025819508) true = box17503_11_gram688_right := by decide +kernel

private def box17503_11_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_left.bind (run row17503Orientation.signs 8 0x60828642604242814081218082408420429682a5a285608482546481928142814081867180418731843121806120))).map Grid.toRows)
private def box17503_11_gram689_run0 : Option (Grid 11) := box17503_11_gram689_run0Rows.map Grid.ofRows
private theorem box17503_11_gram689_run0_eq : (box17503_11_gram688_left.bind (run row17503Orientation.signs 8 0x60828642604242814081218082408420429682a5a285608482546481928142814081867180418731843121806120)) = box17503_11_gram689_run0 := by decide +kernel

private def box17503_11_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram689_run0.bind (run row17503Orientation.signs 8 0x60828642604242814081218082408420429682a5a2856084825464819281))).map Grid.toRows)
private def box17503_11_gram689_run8 : Option (Grid 11) := box17503_11_gram689_run8Rows.map Grid.ofRows
private theorem box17503_11_gram689_run8_eq : (box17503_11_gram689_run0.bind (run row17503Orientation.signs 8 0x60828642604242814081218082408420429682a5a2856084825464819281)) = box17503_11_gram689_run8 := by decide +kernel

private def box17503_11_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram689_run8.bind (run row17503Orientation.signs 7 0x6082864260424281408121808240))).map Grid.toRows)
private def box17503_11_gram689_run16 : Option (Grid 11) := box17503_11_gram689_run16Rows.map Grid.ofRows
private theorem box17503_11_gram689_run16_eq : (box17503_11_gram689_run8.bind (run row17503Orientation.signs 7 0x6082864260424281408121808240)) = box17503_11_gram689_run16 := by decide +kernel

private theorem box17503_11_gram689_run : box17503_11_gram688_left.bind (run row17503Orientation.signs 23 0x60828642604242814081218082408420429682a5a285608482546481928142814081867180418731843121806120) = box17503_11_gram689_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x60828642604242814081218082408420429682a5a285608482546481928142814081867180418731843121806120 box17503_11_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x60828642604242814081218082408420429682a5a2856084825464819281 box17503_11_gram689_run8_eq (box17503_11_gram689_run16_eq))

def box17503_11_gram689 : Tree 11 := .close 23 0x60828642604242814081218082408420429682a5a285608482546481928142814081867180418731843121806120
private theorem box17503_11_gram689_checked : box17503_11_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram688_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram689_run (by decide +kernel)

private def box17503_11_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram688_right.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281908140818671803184a0a98021806120))).map Grid.toRows)
private def box17503_11_gram690_run0 : Option (Grid 11) := box17503_11_gram690_run0Rows.map Grid.ofRows
private theorem box17503_11_gram690_run0_eq : (box17503_11_gram688_right.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281908140818671803184a0a98021806120)) = box17503_11_gram690_run0 := by decide +kernel

private def box17503_11_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram690_run0.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281))).map Grid.toRows)
private def box17503_11_gram690_run8 : Option (Grid 11) := box17503_11_gram690_run8Rows.map Grid.ofRows
private theorem box17503_11_gram690_run8_eq : (box17503_11_gram690_run0.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281)) = box17503_11_gram690_run8 := by decide +kernel

private def box17503_11_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram690_run8.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a46194))).map Grid.toRows)
private def box17503_11_gram690_run16 : Option (Grid 11) := box17503_11_gram690_run16Rows.map Grid.ofRows
private theorem box17503_11_gram690_run16_eq : (box17503_11_gram690_run8.bind (run row17503Orientation.signs 8 0x86428291928186214280218082408420429682a5a28591a46194)) = box17503_11_gram690_run16 := by decide +kernel

private def box17503_11_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram690_run16.bind (run row17503Orientation.signs 5 0x86428291928186214280))).map Grid.toRows)
private def box17503_11_gram690_run24 : Option (Grid 11) := box17503_11_gram690_run24Rows.map Grid.ofRows
private theorem box17503_11_gram690_run24_eq : (box17503_11_gram690_run16.bind (run row17503Orientation.signs 5 0x86428291928186214280)) = box17503_11_gram690_run24 := by decide +kernel

private theorem box17503_11_gram690_run : box17503_11_gram688_right.bind (run row17503Orientation.signs 29 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281908140818671803184a0a98021806120) = box17503_11_gram690_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281908140818671803184a0a98021806120 box17503_11_gram690_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281 box17503_11_gram690_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x86428291928186214280218082408420429682a5a28591a46194 box17503_11_gram690_run16_eq (box17503_11_gram690_run24_eq)))

def box17503_11_gram690 : Tree 11 := .close 29 0x86428291928186214280218082408420429682a5a28591a461948254a9806480428064a991a892814281908140818671803184a0a98021806120
private theorem box17503_11_gram690_checked : box17503_11_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram688_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram690_run (by decide +kernel)

def box17503_11_gram688 : Tree 11 := .split 33 0x82a5619487a38073a25390814081a071a34184a021804310321082a5a38591a470a4807370814081a07184a0a98053a870a4807370814081a34184a042a0a28570a4 1 8 (29851025819508) box17503_11_gram689 box17503_11_gram690
private theorem box17503_11_gram688_checked : box17503_11_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram686_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram688_run box17503_11_gram688_left_eq box17503_11_gram688_right_eq box17503_11_gram689_checked box17503_11_gram690_checked

def box17503_11_gram686 : Tree 11 := .split 19 0x90814081807384a091a470a4408184a0a980807370a49081408184a091a4a071a04140314310 8 10 (-174423483979418) box17503_11_gram687 box17503_11_gram688
private theorem box17503_11_gram686_checked : box17503_11_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram680_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram686_run box17503_11_gram686_left_eq box17503_11_gram686_right_eq box17503_11_gram687_checked box17503_11_gram688_checked

def box17503_11_gram680 : Tree 11 := .split 8 0xa9804381728190817081904187312180 1 10 (174423483979417) box17503_11_gram681 box17503_11_gram686
private theorem box17503_11_gram680_checked : box17503_11_gram680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram679_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram680_run box17503_11_gram680_left_eq box17503_11_gram680_right_eq box17503_11_gram681_checked box17503_11_gram686_checked

private def box17503_11_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram679_right.bind (run row17503Orientation.signs 8 0x6194408184a964a9a9809081a09891a4a980908191a4a9809081904191a88031))).map Grid.toRows)
private def box17503_11_gram691_run0 : Option (Grid 11) := box17503_11_gram691_run0Rows.map Grid.ofRows
private theorem box17503_11_gram691_run0_eq : (box17503_11_gram679_right.bind (run row17503Orientation.signs 8 0x6194408184a964a9a9809081a09891a4a980908191a4a9809081904191a88031)) = box17503_11_gram691_run0 := by decide +kernel

private def box17503_11_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram691_run0.bind (run row17503Orientation.signs 8 0x6194408184a964a9a9809081a09891a4))).map Grid.toRows)
private def box17503_11_gram691_run8 : Option (Grid 11) := box17503_11_gram691_run8Rows.map Grid.ofRows
private theorem box17503_11_gram691_run8_eq : (box17503_11_gram691_run0.bind (run row17503Orientation.signs 8 0x6194408184a964a9a9809081a09891a4)) = box17503_11_gram691_run8 := by decide +kernel

private theorem box17503_11_gram691_run : box17503_11_gram679_right.bind (run row17503Orientation.signs 16 0x6194408184a964a9a9809081a09891a4a980908191a4a9809081904191a88031) = box17503_11_gram691_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6194408184a964a9a9809081a09891a4a980908191a4a9809081904191a88031 box17503_11_gram691_run0_eq (box17503_11_gram691_run8_eq)

private def box17503_11_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram691_run8 0 0 1 10 (174423483979417) false).map Grid.toRows)
private def box17503_11_gram691_left : Option (Grid 11) := box17503_11_gram691_leftRows.map Grid.ofRows
private theorem box17503_11_gram691_left_eq : splitChild? row17503Orientation.signs box17503_11_gram691_run8 0 0 1 10 (174423483979417) false = box17503_11_gram691_left := by decide +kernel

private def box17503_11_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram691_run8 0 0 1 10 (174423483979417) true).map Grid.toRows)
private def box17503_11_gram691_right : Option (Grid 11) := box17503_11_gram691_rightRows.map Grid.ofRows
private theorem box17503_11_gram691_right_eq : splitChild? row17503Orientation.signs box17503_11_gram691_run8 0 0 1 10 (174423483979417) true = box17503_11_gram691_right := by decide +kernel

private theorem box17503_11_gram692_run : box17503_11_gram691_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram691_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram691_left

private def box17503_11_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram691_left 0 0 8 10 (-174423483979418) false).map Grid.toRows)
private def box17503_11_gram692_left : Option (Grid 11) := box17503_11_gram692_leftRows.map Grid.ofRows
private theorem box17503_11_gram692_left_eq : splitChild? row17503Orientation.signs box17503_11_gram691_left 0 0 8 10 (-174423483979418) false = box17503_11_gram692_left := by decide +kernel

private def box17503_11_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram691_left 0 0 8 10 (-174423483979418) true).map Grid.toRows)
private def box17503_11_gram692_right : Option (Grid 11) := box17503_11_gram692_rightRows.map Grid.ofRows
private theorem box17503_11_gram692_right_eq : splitChild? row17503Orientation.signs box17503_11_gram691_left 0 0 8 10 (-174423483979418) true = box17503_11_gram692_right := by decide +kernel

private def box17503_11_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram692_left.bind (run row17503Orientation.signs 8 0xa852a241218082408420429692a142814081803142a0218084a964a981a991a8a09891a4a980))).map Grid.toRows)
private def box17503_11_gram693_run0 : Option (Grid 11) := box17503_11_gram693_run0Rows.map Grid.ofRows
private theorem box17503_11_gram693_run0_eq : (box17503_11_gram692_left.bind (run row17503Orientation.signs 8 0xa852a241218082408420429692a142814081803142a0218084a964a981a991a8a09891a4a980)) = box17503_11_gram693_run0 := by decide +kernel

private def box17503_11_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram693_run0.bind (run row17503Orientation.signs 8 0xa852a241218082408420429692a142814081803142a0))).map Grid.toRows)
private def box17503_11_gram693_run8 : Option (Grid 11) := box17503_11_gram693_run8Rows.map Grid.ofRows
private theorem box17503_11_gram693_run8_eq : (box17503_11_gram693_run0.bind (run row17503Orientation.signs 8 0xa852a241218082408420429692a142814081803142a0)) = box17503_11_gram693_run8 := by decide +kernel

private def box17503_11_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram693_run8.bind (run row17503Orientation.signs 3 0xa852a2412180))).map Grid.toRows)
private def box17503_11_gram693_run16 : Option (Grid 11) := box17503_11_gram693_run16Rows.map Grid.ofRows
private theorem box17503_11_gram693_run16_eq : (box17503_11_gram693_run8.bind (run row17503Orientation.signs 3 0xa852a2412180)) = box17503_11_gram693_run16 := by decide +kernel

private theorem box17503_11_gram693_run : box17503_11_gram692_left.bind (run row17503Orientation.signs 19 0xa852a241218082408420429692a142814081803142a0218084a964a981a991a8a09891a4a980) = box17503_11_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a241218082408420429692a142814081803142a0218084a964a981a991a8a09891a4a980 box17503_11_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a241218082408420429692a142814081803142a0 box17503_11_gram693_run8_eq (box17503_11_gram693_run16_eq))

def box17503_11_gram693 : Tree 11 := .close 19 0xa852a241218082408420429692a142814081803142a0218084a964a981a991a8a09891a4a980
private theorem box17503_11_gram693_checked : box17503_11_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram692_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram693_run (by decide +kernel)

private def box17503_11_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram692_right.bind (run row17503Orientation.signs 2 0x619491a8))).map Grid.toRows)
private def box17503_11_gram694_run0 : Option (Grid 11) := box17503_11_gram694_run0Rows.map Grid.ofRows
private theorem box17503_11_gram694_run0_eq : (box17503_11_gram692_right.bind (run row17503Orientation.signs 2 0x619491a8)) = box17503_11_gram694_run0 := by decide +kernel

private theorem box17503_11_gram694_run : box17503_11_gram692_right.bind (run row17503Orientation.signs 2 0x619491a8) = box17503_11_gram694_run0 :=
  box17503_11_gram694_run0_eq

private def box17503_11_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram694_run0 0 0 1 8 (78286765506018) false).map Grid.toRows)
private def box17503_11_gram694_left : Option (Grid 11) := box17503_11_gram694_leftRows.map Grid.ofRows
private theorem box17503_11_gram694_left_eq : splitChild? row17503Orientation.signs box17503_11_gram694_run0 0 0 1 8 (78286765506018) false = box17503_11_gram694_left := by decide +kernel

private def box17503_11_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram694_run0 0 0 1 8 (78286765506018) true).map Grid.toRows)
private def box17503_11_gram694_right : Option (Grid 11) := box17503_11_gram694_rightRows.map Grid.ofRows
private theorem box17503_11_gram694_right_eq : splitChild? row17503Orientation.signs box17503_11_gram694_run0 0 0 1 8 (78286765506018) true = box17503_11_gram694_right := by decide +kernel

private def box17503_11_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram694_left.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490a9804280421084a19081408180312180))).map Grid.toRows)
private def box17503_11_gram695_run0 : Option (Grid 11) := box17503_11_gram695_run0Rows.map Grid.ofRows
private theorem box17503_11_gram695_run0_eq : (box17503_11_gram694_left.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490a9804280421084a19081408180312180)) = box17503_11_gram695_run0 := by decide +kernel

private def box17503_11_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run0.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490))).map Grid.toRows)
private def box17503_11_gram695_run8 : Option (Grid 11) := box17503_11_gram695_run8Rows.map Grid.ofRows
private theorem box17503_11_gram695_run8_eq : (box17503_11_gram695_run0.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490)) = box17503_11_gram695_run8 := by decide +kernel

private def box17503_11_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run8.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a98042802180))).map Grid.toRows)
private def box17503_11_gram695_run16 : Option (Grid 11) := box17503_11_gram695_run16Rows.map Grid.ofRows
private theorem box17503_11_gram695_run16_eq : (box17503_11_gram695_run8.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a98042802180)) = box17503_11_gram695_run16 := by decide +kernel

private def box17503_11_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run16.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a285))).map Grid.toRows)
private def box17503_11_gram695_run24 : Option (Grid 11) := box17503_11_gram695_run24Rows.map Grid.ofRows
private theorem box17503_11_gram695_run24_eq : (box17503_11_gram695_run16.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a285)) = box17503_11_gram695_run24 := by decide +kernel

private def box17503_11_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run24.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a28692928172818271))).map Grid.toRows)
private def box17503_11_gram695_run32 : Option (Grid 11) := box17503_11_gram695_run32Rows.map Grid.ofRows
private theorem box17503_11_gram695_run32_eq : (box17503_11_gram695_run24.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a28692928172818271)) = box17503_11_gram695_run32 := by decide +kernel

private def box17503_11_gram695_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run32.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5))).map Grid.toRows)
private def box17503_11_gram695_run40 : Option (Grid 11) := box17503_11_gram695_run40Rows.map Grid.ofRows
private theorem box17503_11_gram695_run40_eq : (box17503_11_gram695_run32.bind (run row17503Orientation.signs 8 0x108381628062829192816081867182717261872121806120821021a982a5)) = box17503_11_gram695_run40 := by decide +kernel

private def box17503_11_gram695_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram695_run40.bind (run row17503Orientation.signs 7 0x1083816280628291928160818671))).map Grid.toRows)
private def box17503_11_gram695_run48 : Option (Grid 11) := box17503_11_gram695_run48Rows.map Grid.ofRows
private theorem box17503_11_gram695_run48_eq : (box17503_11_gram695_run40.bind (run row17503Orientation.signs 7 0x1083816280628291928160818671)) = box17503_11_gram695_run48 := by decide +kernel

private theorem box17503_11_gram695_run : box17503_11_gram694_left.bind (run row17503Orientation.signs 55 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490a9804280421084a19081408180312180) = box17503_11_gram695_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490a9804280421084a19081408180312180 box17503_11_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490 box17503_11_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a98042802180 box17503_11_gram695_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a285 box17503_11_gram695_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a28692928172818271 box17503_11_gram695_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x108381628062829192816081867182717261872121806120821021a982a5 box17503_11_gram695_run40_eq (box17503_11_gram695_run48_eq))))))

def box17503_11_gram695 : Tree 11 := .close 55 0x108381628062829192816081867182717261872121806120821021a982a5a2856194608491a286929281728182717261a9802180612064a9729682a5a2856194825491a292819081a9804280218064a982a5a28591a482544081a0418490a9804280421084a19081408180312180
private theorem box17503_11_gram695_checked : box17503_11_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram694_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram695_run (by decide +kernel)

private def box17503_11_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram694_right.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a850a8a098718387a184a1a08190818031))).map Grid.toRows)
private def box17503_11_gram696_run0 : Option (Grid 11) := box17503_11_gram696_run0Rows.map Grid.ofRows
private theorem box17503_11_gram696_run0_eq : (box17503_11_gram694_right.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a850a8a098718387a184a1a08190818031)) = box17503_11_gram696_run0 := by decide +kernel

private def box17503_11_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram696_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a8))).map Grid.toRows)
private def box17503_11_gram696_run8 : Option (Grid 11) := box17503_11_gram696_run8Rows.map Grid.ofRows
private theorem box17503_11_gram696_run8_eq : (box17503_11_gram696_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a8)) = box17503_11_gram696_run8 := by decide +kernel

private def box17503_11_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram696_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052))).map Grid.toRows)
private def box17503_11_gram696_run16 : Option (Grid 11) := box17503_11_gram696_run16Rows.map Grid.ofRows
private theorem box17503_11_gram696_run16_eq : (box17503_11_gram696_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429682a5a28591a48254a980648042806052)) = box17503_11_gram696_run16 := by decide +kernel

private def box17503_11_gram696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram696_run16.bind (run row17503Orientation.signs 6 0x829192812180824084204296))).map Grid.toRows)
private def box17503_11_gram696_run24 : Option (Grid 11) := box17503_11_gram696_run24Rows.map Grid.ofRows
private theorem box17503_11_gram696_run24_eq : (box17503_11_gram696_run16.bind (run row17503Orientation.signs 6 0x829192812180824084204296)) = box17503_11_gram696_run24 := by decide +kernel

private theorem box17503_11_gram696_run : box17503_11_gram694_right.bind (run row17503Orientation.signs 30 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a850a8a098718387a184a1a08190818031) = box17503_11_gram696_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a850a8a098718387a184a1a08190818031 box17503_11_gram696_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a8 box17503_11_gram696_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x82919281218082408420429682a5a28591a48254a980648042806052 box17503_11_gram696_run16_eq (box17503_11_gram696_run24_eq)))

def box17503_11_gram696 : Tree 11 := .close 30 0x82919281218082408420429682a5a28591a48254a980648042806052928142814081867142a08490218091a850a8a098718387a184a1a08190818031
private theorem box17503_11_gram696_checked : box17503_11_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram694_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram696_run (by decide +kernel)

def box17503_11_gram694 : Tree 11 := .split 2 0x619491a8 1 8 (78286765506018) box17503_11_gram695 box17503_11_gram696
private theorem box17503_11_gram694_checked : box17503_11_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram692_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram694_run box17503_11_gram694_left_eq box17503_11_gram694_right_eq box17503_11_gram695_checked box17503_11_gram696_checked

def box17503_11_gram692 : Tree 11 := .split 0 0x0 8 10 (-174423483979418) box17503_11_gram693 box17503_11_gram694
private theorem box17503_11_gram692_checked : box17503_11_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram692_run box17503_11_gram692_left_eq box17503_11_gram692_right_eq box17503_11_gram693_checked box17503_11_gram694_checked

private def box17503_11_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram691_right.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a460847183867387a184a1a371a841a041a031))).map Grid.toRows)
private def box17503_11_gram697_run0 : Option (Grid 11) := box17503_11_gram697_run0Rows.map Grid.ofRows
private theorem box17503_11_gram697_run0_eq : (box17503_11_gram691_right.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a460847183867387a184a1a371a841a041a031)) = box17503_11_gram697_run0 := by decide +kernel

private def box17503_11_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run0.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a46084))).map Grid.toRows)
private def box17503_11_gram697_run8 : Option (Grid 11) := box17503_11_gram697_run8Rows.map Grid.ofRows
private theorem box17503_11_gram697_run8_eq : (box17503_11_gram697_run0.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a46084)) = box17503_11_gram697_run8 := by decide +kernel

private def box17503_11_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run8.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a941))).map Grid.toRows)
private def box17503_11_gram697_run16 : Option (Grid 11) := box17503_11_gram697_run16Rows.map Grid.ofRows
private theorem box17503_11_gram697_run16_eq : (box17503_11_gram697_run8.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a941)) = box17503_11_gram697_run16 := by decide +kernel

private def box17503_11_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run16.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4))).map Grid.toRows)
private def box17503_11_gram697_run24 : Option (Grid 11) := box17503_11_gram697_run24Rows.map Grid.ofRows
private theorem box17503_11_gram697_run24_eq : (box17503_11_gram697_run16.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4)) = box17503_11_gram697_run24 := by decide +kernel

private def box17503_11_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run24.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a980))).map Grid.toRows)
private def box17503_11_gram697_run32 : Option (Grid 11) := box17503_11_gram697_run32Rows.map Grid.ofRows
private theorem box17503_11_gram697_run32_eq : (box17503_11_gram697_run24.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a980)) = box17503_11_gram697_run32 := by decide +kernel

private def box17503_11_gram697_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run32.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081))).map Grid.toRows)
private def box17503_11_gram697_run40 : Option (Grid 11) := box17503_11_gram697_run40Rows.map Grid.ofRows
private theorem box17503_11_gram697_run40_eq : (box17503_11_gram697_run32.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081)) = box17503_11_gram697_run40 := by decide +kernel

private def box17503_11_gram697_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run40.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385))).map Grid.toRows)
private def box17503_11_gram697_run48 : Option (Grid 11) := box17503_11_gram697_run48Rows.map Grid.ofRows
private theorem box17503_11_gram697_run48_eq : (box17503_11_gram697_run40.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385)) = box17503_11_gram697_run48 := by decide +kernel

private def box17503_11_gram697_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run48.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490))).map Grid.toRows)
private def box17503_11_gram697_run56 : Option (Grid 11) := box17503_11_gram697_run56Rows.map Grid.ofRows
private theorem box17503_11_gram697_run56_eq : (box17503_11_gram697_run48.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490)) = box17503_11_gram697_run56 := by decide +kernel

private def box17503_11_gram697_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run56.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a46194608490629781))).map Grid.toRows)
private def box17503_11_gram697_run64 : Option (Grid 11) := box17503_11_gram697_run64Rows.map Grid.ofRows
private theorem box17503_11_gram697_run64_eq : (box17503_11_gram697_run56.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a46194608490629781)) = box17503_11_gram697_run64 := by decide +kernel

private def box17503_11_gram697_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run64.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9))).map Grid.toRows)
private def box17503_11_gram697_run72 : Option (Grid 11) := box17503_11_gram697_run72Rows.map Grid.ofRows
private theorem box17503_11_gram697_run72_eq : (box17503_11_gram697_run64.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9)) = box17503_11_gram697_run72 := by decide +kernel

private def box17503_11_gram697_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run72.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271))).map Grid.toRows)
private def box17503_11_gram697_run80 : Option (Grid 11) := box17503_11_gram697_run80Rows.map Grid.ofRows
private theorem box17503_11_gram697_run80_eq : (box17503_11_gram697_run72.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271)) = box17503_11_gram697_run80 := by decide +kernel

private def box17503_11_gram697_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run80.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9))).map Grid.toRows)
private def box17503_11_gram697_run88 : Option (Grid 11) := box17503_11_gram697_run88Rows.map Grid.ofRows
private theorem box17503_11_gram697_run88_eq : (box17503_11_gram697_run80.bind (run row17503Orientation.signs 8 0x108380626081862121808240612084a921a9)) = box17503_11_gram697_run88 := by decide +kernel

private def box17503_11_gram697_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram697_run88.bind (run row17503Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17503_11_gram697_run96 : Option (Grid 11) := box17503_11_gram697_run96Rows.map Grid.ofRows
private theorem box17503_11_gram697_run96_eq : (box17503_11_gram697_run88.bind (run row17503Orientation.signs 1 0x1083)) = box17503_11_gram697_run96 := by decide +kernel

private theorem box17503_11_gram697_run : box17503_11_gram691_right.bind (run row17503Orientation.signs 97 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a460847183867387a184a1a371a841a041a031) = box17503_11_gram697_run96 :=
  run_from_eq row17503Orientation.signs 8 89 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a460847183867387a184a1a371a841a041a031 box17503_11_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 81 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a46084 box17503_11_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 73 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a941 box17503_11_gram697_run16_eq (run_from_eq row17503Orientation.signs 8 65 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4 box17503_11_gram697_run24_eq (run_from_eq row17503Orientation.signs 8 57 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a980 box17503_11_gram697_run32_eq (run_from_eq row17503Orientation.signs 8 49 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081 box17503_11_gram697_run40_eq (run_from_eq row17503Orientation.signs 8 41 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385 box17503_11_gram697_run48_eq (run_from_eq row17503Orientation.signs 8 33 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490 box17503_11_gram697_run56_eq (run_from_eq row17503Orientation.signs 8 25 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a46194608490629781 box17503_11_gram697_run64_eq (run_from_eq row17503Orientation.signs 8 17 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9 box17503_11_gram697_run72_eq (run_from_eq row17503Orientation.signs 8 9 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271 box17503_11_gram697_run80_eq (run_from_eq row17503Orientation.signs 8 1 0x108380626081862121808240612084a921a9 box17503_11_gram697_run88_eq (box17503_11_gram697_run96_eq))))))))))))

def box17503_11_gram697 : Tree 11 := .close 97 0x108380626081862121808240612084a921a9429682a5a28591a46081408186719271a84142a08490a98064808240612084a9429682a5a28591a461946084906297819081408186719271a841a03142a08490a98064808240612084a9429682a5a385a28591a4619460849062978190816081408186719271a841a03142a08490a9806480612084a953a882a5a385a28591a4619460849781908140818671a371a9416480612053a891a882a5a28591a460847183867387a184a1a371a841a041a031
private theorem box17503_11_gram697_checked : box17503_11_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram691_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram697_run (by decide +kernel)

def box17503_11_gram691 : Tree 11 := .split 16 0x6194408184a964a9a9809081a09891a4a980908191a4a9809081904191a88031 1 10 (174423483979417) box17503_11_gram692 box17503_11_gram697
private theorem box17503_11_gram691_checked : box17503_11_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram679_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram691_run box17503_11_gram691_left_eq box17503_11_gram691_right_eq box17503_11_gram692_checked box17503_11_gram697_checked

def box17503_11_gram679 : Tree 11 := .split 11 0x82a5a385a28591a453a882a5a385a285408184a5a985 1 8 (54068895662763) box17503_11_gram680 box17503_11_gram691
theorem box17503_11_gram679_checked : box17503_11_gram679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram678_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram679_run box17503_11_gram679_left_eq box17503_11_gram679_right_eq box17503_11_gram680_checked box17503_11_gram691_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

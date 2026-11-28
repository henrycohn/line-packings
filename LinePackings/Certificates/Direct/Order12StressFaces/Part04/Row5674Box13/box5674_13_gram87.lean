module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box13.Bounds

/-! # Gram checks for row 5674 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram55_right.bind (run row5674Orientation.signs 4 0x4091906390319321))).map Grid.toRows)
private def box5674_13_gram87_run0 : Option (Grid 12) := box5674_13_gram87_run0Rows.map Grid.ofRows
private theorem box5674_13_gram87_run0_eq : (box5674_13_gram55_right.bind (run row5674Orientation.signs 4 0x4091906390319321)) = box5674_13_gram87_run0 := by decide +kernel

private theorem box5674_13_gram87_run : box5674_13_gram55_right.bind (run row5674Orientation.signs 4 0x4091906390319321) = box5674_13_gram87_run0 :=
  box5674_13_gram87_run0_eq

private def box5674_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram87_run0 0 0 3 9 (-158045361951039) false).map Grid.toRows)
private def box5674_13_gram87_left : Option (Grid 12) := box5674_13_gram87_leftRows.map Grid.ofRows
private theorem box5674_13_gram87_left_eq : splitChild? row5674Orientation.signs box5674_13_gram87_run0 0 0 3 9 (-158045361951039) false = box5674_13_gram87_left := by decide +kernel

private def box5674_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram87_run0 0 0 3 9 (-158045361951039) true).map Grid.toRows)
private def box5674_13_gram87_right : Option (Grid 12) := box5674_13_gram87_rightRows.map Grid.ofRows
private theorem box5674_13_gram87_right_eq : splitChild? row5674Orientation.signs box5674_13_gram87_run0 0 0 3 9 (-158045361951039) true = box5674_13_gram87_right := by decide +kernel

private def box5674_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram87_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram88_run0 : Option (Grid 12) := box5674_13_gram88_run0Rows.map Grid.ofRows
private theorem box5674_13_gram88_run0_eq : (box5674_13_gram87_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram88_run0 := by decide +kernel

private theorem box5674_13_gram88_run : box5674_13_gram87_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram88_run0 :=
  box5674_13_gram88_run0_eq

def box5674_13_gram88 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram88_checked : box5674_13_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram88_run (by decide +kernel)

private def box5674_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram87_right.bind (run row5674Orientation.signs 8 0xb062b932321042302130321043914091429021303296b29391739063))).map Grid.toRows)
private def box5674_13_gram89_run0 : Option (Grid 12) := box5674_13_gram89_run0Rows.map Grid.ofRows
private theorem box5674_13_gram89_run0_eq : (box5674_13_gram87_right.bind (run row5674Orientation.signs 8 0xb062b932321042302130321043914091429021303296b29391739063)) = box5674_13_gram89_run0 := by decide +kernel

private def box5674_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram89_run0.bind (run row5674Orientation.signs 6 0xb062b9323210423021303210))).map Grid.toRows)
private def box5674_13_gram89_run8 : Option (Grid 12) := box5674_13_gram89_run8Rows.map Grid.ofRows
private theorem box5674_13_gram89_run8_eq : (box5674_13_gram89_run0.bind (run row5674Orientation.signs 6 0xb062b9323210423021303210)) = box5674_13_gram89_run8 := by decide +kernel

private theorem box5674_13_gram89_run : box5674_13_gram87_right.bind (run row5674Orientation.signs 14 0xb062b932321042302130321043914091429021303296b29391739063) = box5674_13_gram89_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb062b932321042302130321043914091429021303296b29391739063 box5674_13_gram89_run0_eq (box5674_13_gram89_run8_eq)

private def box5674_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram89_run8 0 0 7 9 (-95661427252296) false).map Grid.toRows)
private def box5674_13_gram89_left : Option (Grid 12) := box5674_13_gram89_leftRows.map Grid.ofRows
private theorem box5674_13_gram89_left_eq : splitChild? row5674Orientation.signs box5674_13_gram89_run8 0 0 7 9 (-95661427252296) false = box5674_13_gram89_left := by decide +kernel

private def box5674_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram89_run8 0 0 7 9 (-95661427252296) true).map Grid.toRows)
private def box5674_13_gram89_right : Option (Grid 12) := box5674_13_gram89_rightRows.map Grid.ofRows
private theorem box5674_13_gram89_right_eq : splitChild? row5674Orientation.signs box5674_13_gram89_run8 0 0 7 9 (-95661427252296) true = box5674_13_gram89_right := by decide +kernel

private def box5674_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram89_left.bind (run row5674Orientation.signs 3 0x903191737193))).map Grid.toRows)
private def box5674_13_gram90_run0 : Option (Grid 12) := box5674_13_gram90_run0Rows.map Grid.ofRows
private theorem box5674_13_gram90_run0_eq : (box5674_13_gram89_left.bind (run row5674Orientation.signs 3 0x903191737193)) = box5674_13_gram90_run0 := by decide +kernel

private theorem box5674_13_gram90_run : box5674_13_gram89_left.bind (run row5674Orientation.signs 3 0x903191737193) = box5674_13_gram90_run0 :=
  box5674_13_gram90_run0_eq

private def box5674_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram90_run0 0 0 3 9 (-143943631683412) false).map Grid.toRows)
private def box5674_13_gram90_left : Option (Grid 12) := box5674_13_gram90_leftRows.map Grid.ofRows
private theorem box5674_13_gram90_left_eq : splitChild? row5674Orientation.signs box5674_13_gram90_run0 0 0 3 9 (-143943631683412) false = box5674_13_gram90_left := by decide +kernel

private def box5674_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram90_run0 0 0 3 9 (-143943631683412) true).map Grid.toRows)
private def box5674_13_gram90_right : Option (Grid 12) := box5674_13_gram90_rightRows.map Grid.ofRows
private theorem box5674_13_gram90_right_eq : splitChild? row5674Orientation.signs box5674_13_gram90_run0 0 0 3 9 (-143943631683412) true = box5674_13_gram90_right := by decide +kernel

private def box5674_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram90_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram91_run0 : Option (Grid 12) := box5674_13_gram91_run0Rows.map Grid.ofRows
private theorem box5674_13_gram91_run0_eq : (box5674_13_gram90_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram91_run0 := by decide +kernel

private theorem box5674_13_gram91_run : box5674_13_gram90_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram91_run0 :=
  box5674_13_gram91_run0_eq

def box5674_13_gram91 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram91_checked : box5674_13_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram91_run (by decide +kernel)

private def box5674_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram90_right.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b93243914091213032967693b29360939063))).map Grid.toRows)
private def box5674_13_gram92_run0 : Option (Grid 12) := box5674_13_gram92_run0Rows.map Grid.ofRows
private theorem box5674_13_gram92_run0_eq : (box5674_13_gram90_right.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b93243914091213032967693b29360939063)) = box5674_13_gram92_run0 := by decide +kernel

private def box5674_13_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram92_run0.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b932))).map Grid.toRows)
private def box5674_13_gram92_run8 : Option (Grid 12) := box5674_13_gram92_run8Rows.map Grid.ofRows
private theorem box5674_13_gram92_run8_eq : (box5674_13_gram92_run0.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b932)) = box5674_13_gram92_run8 := by decide +kernel

private def box5674_13_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram92_run8.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b430))).map Grid.toRows)
private def box5674_13_gram92_run16 : Option (Grid 12) := box5674_13_gram92_run16Rows.map Grid.ofRows
private theorem box5674_13_gram92_run16_eq : (box5674_13_gram92_run8.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b430)) = box5674_13_gram92_run16 := by decide +kernel

private def box5674_13_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram92_run16.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b094))).map Grid.toRows)
private def box5674_13_gram92_run24 : Option (Grid 12) := box5674_13_gram92_run24Rows.map Grid.ofRows
private theorem box5674_13_gram92_run24_eq : (box5674_13_gram92_run16.bind (run row5674Orientation.signs 8 0x3210219442b3b2434291b4302130321042b6b396b094)) = box5674_13_gram92_run24 := by decide +kernel

private def box5674_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram92_run24.bind (run row5674Orientation.signs 3 0x3210219442b3))).map Grid.toRows)
private def box5674_13_gram92_run32 : Option (Grid 12) := box5674_13_gram92_run32Rows.map Grid.ofRows
private theorem box5674_13_gram92_run32_eq : (box5674_13_gram92_run24.bind (run row5674Orientation.signs 3 0x3210219442b3)) = box5674_13_gram92_run32 := by decide +kernel

private theorem box5674_13_gram92_run : box5674_13_gram90_right.bind (run row5674Orientation.signs 35 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b93243914091213032967693b29360939063) = box5674_13_gram92_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b93243914091213032967693b29360939063 box5674_13_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b932 box5674_13_gram92_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b430 box5674_13_gram92_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x3210219442b3b2434291b4302130321042b6b396b094 box5674_13_gram92_run24_eq (box5674_13_gram92_run32_eq))))

def box5674_13_gram92 : Tree 12 := .close 35 0x3210219442b3b2434291b4302130321042b6b396b0946492b93264914391429140919031b43021303210b396619391737163b062b93243914091213032967693b29360939063
private theorem box5674_13_gram92_checked : box5674_13_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram92_run (by decide +kernel)

def box5674_13_gram90 : Tree 12 := .split 3 0x903191737193 3 9 (-143943631683412) box5674_13_gram91 box5674_13_gram92
private theorem box5674_13_gram90_checked : box5674_13_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box5674_13_gram90_run box5674_13_gram90_left_eq box5674_13_gram90_right_eq box5674_13_gram91_checked box5674_13_gram92_checked

private def box5674_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram89_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173))).map Grid.toRows)
private def box5674_13_gram93_run0 : Option (Grid 12) := box5674_13_gram93_run0Rows.map Grid.ofRows
private theorem box5674_13_gram93_run0_eq : (box5674_13_gram89_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173)) = box5674_13_gram93_run0 := by decide +kernel

private theorem box5674_13_gram93_run : box5674_13_gram89_right.bind (run row5674Orientation.signs 7 0xb073439140919031b79676939173) = box5674_13_gram93_run0 :=
  box5674_13_gram93_run0_eq

private def box5674_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram93_run0 0 0 3 9 (-143943631683412) false).map Grid.toRows)
private def box5674_13_gram93_left : Option (Grid 12) := box5674_13_gram93_leftRows.map Grid.ofRows
private theorem box5674_13_gram93_left_eq : splitChild? row5674Orientation.signs box5674_13_gram93_run0 0 0 3 9 (-143943631683412) false = box5674_13_gram93_left := by decide +kernel

private def box5674_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_13_gram93_run0 0 0 3 9 (-143943631683412) true).map Grid.toRows)
private def box5674_13_gram93_right : Option (Grid 12) := box5674_13_gram93_rightRows.map Grid.ofRows
private theorem box5674_13_gram93_right_eq : splitChild? row5674Orientation.signs box5674_13_gram93_run0 0 0 3 9 (-143943631683412) true = box5674_13_gram93_right := by decide +kernel

private def box5674_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram93_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_13_gram94_run0 : Option (Grid 12) := box5674_13_gram94_run0Rows.map Grid.ofRows
private theorem box5674_13_gram94_run0_eq : (box5674_13_gram93_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_13_gram94_run0 := by decide +kernel

private theorem box5674_13_gram94_run : box5674_13_gram93_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_13_gram94_run0 :=
  box5674_13_gram94_run0_eq

def box5674_13_gram94 : Tree 12 := .close 1 0x9031
private theorem box5674_13_gram94_checked : box5674_13_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box5674_13_gram94_run (by decide +kernel)

private def box5674_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram93_right.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430b796b39632967693b29391739063b932))).map Grid.toRows)
private def box5674_13_gram95_run0 : Option (Grid 12) := box5674_13_gram95_run0Rows.map Grid.ofRows
private theorem box5674_13_gram95_run0_eq : (box5674_13_gram93_right.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430b796b39632967693b29391739063b932)) = box5674_13_gram95_run0 := by decide +kernel

private def box5674_13_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram95_run0.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430))).map Grid.toRows)
private def box5674_13_gram95_run8 : Option (Grid 12) := box5674_13_gram95_run8Rows.map Grid.ofRows
private theorem box5674_13_gram95_run8_eq : (box5674_13_gram95_run0.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430)) = box5674_13_gram95_run8 := by decide +kernel

private def box5674_13_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram95_run8.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396))).map Grid.toRows)
private def box5674_13_gram95_run16 : Option (Grid 12) := box5674_13_gram95_run16Rows.map Grid.ofRows
private theorem box5674_13_gram95_run16_eq : (box5674_13_gram95_run8.bind (run row5674Orientation.signs 8 0x312021b6b18481747490b43074b8b796b396)) = box5674_13_gram95_run16 := by decide +kernel

private def box5674_13_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_13_gram95_run16.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_13_gram95_run24 : Option (Grid 12) := box5674_13_gram95_run24Rows.map Grid.ofRows
private theorem box5674_13_gram95_run24_eq : (box5674_13_gram95_run16.bind (run row5674Orientation.signs 1 0x3120)) = box5674_13_gram95_run24 := by decide +kernel

private theorem box5674_13_gram95_run : box5674_13_gram93_right.bind (run row5674Orientation.signs 25 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430b796b39632967693b29391739063b932) = box5674_13_gram95_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430b796b39632967693b29391739063b932 box5674_13_gram95_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430 box5674_13_gram95_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x312021b6b18481747490b43074b8b796b396 box5674_13_gram95_run16_eq (box5674_13_gram95_run24_eq)))

def box5674_13_gram95 : Tree 12 := .close 25 0x312021b6b18481747490b43074b8b796b396b0737163b062b932439140919031b430b796b39632967693b29391739063b932
private theorem box5674_13_gram95_checked : box5674_13_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box5674_13_gram95_run (by decide +kernel)

def box5674_13_gram93 : Tree 12 := .split 7 0xb073439140919031b79676939173 3 9 (-143943631683412) box5674_13_gram94 box5674_13_gram95
private theorem box5674_13_gram93_checked : box5674_13_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram93_run box5674_13_gram93_left_eq box5674_13_gram93_right_eq box5674_13_gram94_checked box5674_13_gram95_checked

def box5674_13_gram89 : Tree 12 := .split 14 0xb062b932321042302130321043914091429021303296b29391739063 7 9 (-95661427252296) box5674_13_gram90 box5674_13_gram93
private theorem box5674_13_gram89_checked : box5674_13_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram89_run box5674_13_gram89_left_eq box5674_13_gram89_right_eq box5674_13_gram90_checked box5674_13_gram93_checked

def box5674_13_gram87 : Tree 12 := .split 4 0x4091906390319321 3 9 (-158045361951039) box5674_13_gram88 box5674_13_gram89
theorem box5674_13_gram87_checked : box5674_13_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box5674_13_gram87_run box5674_13_gram87_left_eq box5674_13_gram87_right_eq box5674_13_gram88_checked box5674_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_12_gram4_run : box5674_12_gram3_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram3_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram3_left

private def box5674_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram3_left 0 0 1 9 (67567393683294) false).map Grid.toRows)
private def box5674_12_gram4_left : Option (Grid 12) := box5674_12_gram4_leftRows.map Grid.ofRows
private theorem box5674_12_gram4_left_eq : splitChild? row5674Orientation.signs box5674_12_gram3_left 0 0 1 9 (67567393683294) false = box5674_12_gram4_left := by decide +kernel

private def box5674_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram3_left 0 0 1 9 (67567393683294) true).map Grid.toRows)
private def box5674_12_gram4_right : Option (Grid 12) := box5674_12_gram4_rightRows.map Grid.ofRows
private theorem box5674_12_gram4_right_eq : splitChild? row5674Orientation.signs box5674_12_gram3_left 0 0 1 9 (67567393683294) true = box5674_12_gram4_right := by decide +kernel

private def box5674_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram4_left.bind (run row5674Orientation.signs 8 0x74988194987474989874749898747498987474989874))).map Grid.toRows)
private def box5674_12_gram5_run0 : Option (Grid 12) := box5674_12_gram5_run0Rows.map Grid.ofRows
private theorem box5674_12_gram5_run0_eq : (box5674_12_gram4_left.bind (run row5674Orientation.signs 8 0x74988194987474989874749898747498987474989874)) = box5674_12_gram5_run0 := by decide +kernel

private def box5674_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram5_run0.bind (run row5674Orientation.signs 3 0x749881949874))).map Grid.toRows)
private def box5674_12_gram5_run8 : Option (Grid 12) := box5674_12_gram5_run8Rows.map Grid.ofRows
private theorem box5674_12_gram5_run8_eq : (box5674_12_gram5_run0.bind (run row5674Orientation.signs 3 0x749881949874)) = box5674_12_gram5_run8 := by decide +kernel

private theorem box5674_12_gram5_run : box5674_12_gram4_left.bind (run row5674Orientation.signs 11 0x74988194987474989874749898747498987474989874) = box5674_12_gram5_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x74988194987474989874749898747498987474989874 box5674_12_gram5_run0_eq (box5674_12_gram5_run8_eq)

private def box5674_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram5_run8 0 0 3 9 (-169065326149349) false).map Grid.toRows)
private def box5674_12_gram5_left : Option (Grid 12) := box5674_12_gram5_leftRows.map Grid.ofRows
private theorem box5674_12_gram5_left_eq : splitChild? row5674Orientation.signs box5674_12_gram5_run8 0 0 3 9 (-169065326149349) false = box5674_12_gram5_left := by decide +kernel

private def box5674_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram5_run8 0 0 3 9 (-169065326149349) true).map Grid.toRows)
private def box5674_12_gram5_right : Option (Grid 12) := box5674_12_gram5_rightRows.map Grid.ofRows
private theorem box5674_12_gram5_right_eq : splitChild? row5674Orientation.signs box5674_12_gram5_run8 0 0 3 9 (-169065326149349) true = box5674_12_gram5_right := by decide +kernel

private def box5674_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram5_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram6_run0 : Option (Grid 12) := box5674_12_gram6_run0Rows.map Grid.ofRows
private theorem box5674_12_gram6_run0_eq : (box5674_12_gram5_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram6_run0 := by decide +kernel

private theorem box5674_12_gram6_run : box5674_12_gram5_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram6_run0 :=
  box5674_12_gram6_run0_eq

def box5674_12_gram6 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram6_checked : box5674_12_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram6_run (by decide +kernel)

private def box5674_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram5_right.bind (run row5674Orientation.signs 8 0xb162b062b291b798b396b184b932b291b498b932b291b184b498b932))).map Grid.toRows)
private def box5674_12_gram7_run0 : Option (Grid 12) := box5674_12_gram7_run0Rows.map Grid.ofRows
private theorem box5674_12_gram7_run0_eq : (box5674_12_gram5_right.bind (run row5674Orientation.signs 8 0xb162b062b291b798b396b184b932b291b498b932b291b184b498b932)) = box5674_12_gram7_run0 := by decide +kernel

private def box5674_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram7_run0.bind (run row5674Orientation.signs 6 0xb162b062b291b798b396b184))).map Grid.toRows)
private def box5674_12_gram7_run8 : Option (Grid 12) := box5674_12_gram7_run8Rows.map Grid.ofRows
private theorem box5674_12_gram7_run8_eq : (box5674_12_gram7_run0.bind (run row5674Orientation.signs 6 0xb162b062b291b798b396b184)) = box5674_12_gram7_run8 := by decide +kernel

private theorem box5674_12_gram7_run : box5674_12_gram5_right.bind (run row5674Orientation.signs 14 0xb162b062b291b798b396b184b932b291b498b932b291b184b498b932) = box5674_12_gram7_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb162b062b291b798b396b184b932b291b498b932b291b184b498b932 box5674_12_gram7_run0_eq (box5674_12_gram7_run8_eq)

private def box5674_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram7_run8 0 0 7 9 (-185840251373118) false).map Grid.toRows)
private def box5674_12_gram7_left : Option (Grid 12) := box5674_12_gram7_leftRows.map Grid.ofRows
private theorem box5674_12_gram7_left_eq : splitChild? row5674Orientation.signs box5674_12_gram7_run8 0 0 7 9 (-185840251373118) false = box5674_12_gram7_left := by decide +kernel

private def box5674_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram7_run8 0 0 7 9 (-185840251373118) true).map Grid.toRows)
private def box5674_12_gram7_right : Option (Grid 12) := box5674_12_gram7_rightRows.map Grid.ofRows
private theorem box5674_12_gram7_right_eq : splitChild? row5674Orientation.signs box5674_12_gram7_run8 0 0 7 9 (-185840251373118) true = box5674_12_gram7_right := by decide +kernel

private def box5674_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_12_gram8_run0 : Option (Grid 12) := box5674_12_gram8_run0Rows.map Grid.ofRows
private theorem box5674_12_gram8_run0_eq : (box5674_12_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_12_gram8_run0 := by decide +kernel

private theorem box5674_12_gram8_run : box5674_12_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_12_gram8_run0 :=
  box5674_12_gram8_run0_eq

def box5674_12_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_12_gram8_checked : box5674_12_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram8_run (by decide +kernel)

private def box5674_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram7_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b430b031b074403143a9a497a397))).map Grid.toRows)
private def box5674_12_gram9_run0 : Option (Grid 12) := box5674_12_gram9_run0Rows.map Grid.ofRows
private theorem box5674_12_gram9_run0_eq : (box5674_12_gram7_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b430b031b074403143a9a497a397)) = box5674_12_gram9_run0 := by decide +kernel

private def box5674_12_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram9_run0.bind (run row5674Orientation.signs 5 0x632121306120321021b6))).map Grid.toRows)
private def box5674_12_gram9_run8 : Option (Grid 12) := box5674_12_gram9_run8Rows.map Grid.ofRows
private theorem box5674_12_gram9_run8_eq : (box5674_12_gram9_run0.bind (run row5674Orientation.signs 5 0x632121306120321021b6)) = box5674_12_gram9_run8 := by decide +kernel

private theorem box5674_12_gram9_run : box5674_12_gram7_right.bind (run row5674Orientation.signs 13 0x632121306120321021b6b184b430b031b074403143a9a497a397) = box5674_12_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x632121306120321021b6b184b430b031b074403143a9a497a397 box5674_12_gram9_run0_eq (box5674_12_gram9_run8_eq)

def box5674_12_gram9 : Tree 12 := .close 13 0x632121306120321021b6b184b430b031b074403143a9a497a397
private theorem box5674_12_gram9_checked : box5674_12_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram9_run (by decide +kernel)

def box5674_12_gram7 : Tree 12 := .split 14 0xb162b062b291b798b396b184b932b291b498b932b291b184b498b932 7 9 (-185840251373118) box5674_12_gram8 box5674_12_gram9
private theorem box5674_12_gram7_checked : box5674_12_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram7_run box5674_12_gram7_left_eq box5674_12_gram7_right_eq box5674_12_gram8_checked box5674_12_gram9_checked

def box5674_12_gram5 : Tree 12 := .split 11 0x74988194987474989874749898747498987474989874 3 9 (-169065326149349) box5674_12_gram6 box5674_12_gram7
private theorem box5674_12_gram5_checked : box5674_12_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram5_run box5674_12_gram5_left_eq box5674_12_gram5_right_eq box5674_12_gram6_checked box5674_12_gram7_checked

private def box5674_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram4_right.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498b1849874b4987498819498747498987474989874403174989874b93243919321))).map Grid.toRows)
private def box5674_12_gram10_run0 : Option (Grid 12) := box5674_12_gram10_run0Rows.map Grid.ofRows
private theorem box5674_12_gram10_run0_eq : (box5674_12_gram4_right.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498b1849874b4987498819498747498987474989874403174989874b93243919321)) = box5674_12_gram10_run0 := by decide +kernel

private def box5674_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram10_run0.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498b1849874b49874988194987474989874))).map Grid.toRows)
private def box5674_12_gram10_run8 : Option (Grid 12) := box5674_12_gram10_run8Rows.map Grid.ofRows
private theorem box5674_12_gram10_run8_eq : (box5674_12_gram10_run0.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498b1849874b49874988194987474989874)) = box5674_12_gram10_run8 := by decide +kernel

private def box5674_12_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram10_run8.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498))).map Grid.toRows)
private def box5674_12_gram10_run16 : Option (Grid 12) := box5674_12_gram10_run16Rows.map Grid.ofRows
private theorem box5674_12_gram10_run16_eq : (box5674_12_gram10_run8.bind (run row5674Orientation.signs 8 0xb184b49881949874b162b932b2917498)) = box5674_12_gram10_run16 := by decide +kernel

private theorem box5674_12_gram10_run : box5674_12_gram4_right.bind (run row5674Orientation.signs 24 0xb184b49881949874b162b932b2917498b1849874b4987498819498747498987474989874403174989874b93243919321) = box5674_12_gram10_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0xb184b49881949874b162b932b2917498b1849874b4987498819498747498987474989874403174989874b93243919321 box5674_12_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 8 0xb184b49881949874b162b932b2917498b1849874b49874988194987474989874 box5674_12_gram10_run8_eq (box5674_12_gram10_run16_eq))

private def box5674_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram10_run16 0 0 3 9 (-158124953284842) false).map Grid.toRows)
private def box5674_12_gram10_left : Option (Grid 12) := box5674_12_gram10_leftRows.map Grid.ofRows
private theorem box5674_12_gram10_left_eq : splitChild? row5674Orientation.signs box5674_12_gram10_run16 0 0 3 9 (-158124953284842) false = box5674_12_gram10_left := by decide +kernel

private def box5674_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram10_run16 0 0 3 9 (-158124953284842) true).map Grid.toRows)
private def box5674_12_gram10_right : Option (Grid 12) := box5674_12_gram10_rightRows.map Grid.ofRows
private theorem box5674_12_gram10_right_eq : splitChild? row5674Orientation.signs box5674_12_gram10_run16 0 0 3 9 (-158124953284842) true = box5674_12_gram10_right := by decide +kernel

private def box5674_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram10_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram11_run0 : Option (Grid 12) := box5674_12_gram11_run0Rows.map Grid.ofRows
private theorem box5674_12_gram11_run0_eq : (box5674_12_gram10_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram11_run0 := by decide +kernel

private theorem box5674_12_gram11_run : box5674_12_gram10_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram11_run0 :=
  box5674_12_gram11_run0_eq

def box5674_12_gram11 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram11_checked : box5674_12_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram11_run (by decide +kernel)

private def box5674_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram10_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b29140712130b798b498329676937193b932b291))).map Grid.toRows)
private def box5674_12_gram12_run0 : Option (Grid 12) := box5674_12_gram12_run0Rows.map Grid.ofRows
private theorem box5674_12_gram12_run0_eq : (box5674_12_gram10_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b29140712130b798b498329676937193b932b291)) = box5674_12_gram12_run0 := by decide +kernel

private def box5674_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram12_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b2914071))).map Grid.toRows)
private def box5674_12_gram12_run8 : Option (Grid 12) := box5674_12_gram12_run8Rows.map Grid.ofRows
private theorem box5674_12_gram12_run8_eq : (box5674_12_gram12_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b2914071)) = box5674_12_gram12_run8 := by decide +kernel

private def box5674_12_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram12_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031))).map Grid.toRows)
private def box5674_12_gram12_run16 : Option (Grid 12) := box5674_12_gram12_run16Rows.map Grid.ofRows
private theorem box5674_12_gram12_run16_eq : (box5674_12_gram12_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b291b430b062b932b2914071b031)) = box5674_12_gram12_run16 := by decide +kernel

private def box5674_12_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram12_run16.bind (run row5674Orientation.signs 5 0x632121306120321021b6))).map Grid.toRows)
private def box5674_12_gram12_run24 : Option (Grid 12) := box5674_12_gram12_run24Rows.map Grid.ofRows
private theorem box5674_12_gram12_run24_eq : (box5674_12_gram12_run16.bind (run row5674Orientation.signs 5 0x632121306120321021b6)) = box5674_12_gram12_run24 := by decide +kernel

private theorem box5674_12_gram12_run : box5674_12_gram10_right.bind (run row5674Orientation.signs 29 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b29140712130b798b498329676937193b932b291) = box5674_12_gram12_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b29140712130b798b498329676937193b932b291 box5674_12_gram12_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b2914071 box5674_12_gram12_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x632121306120321021b6b184b291b430b062b932b2914071b031 box5674_12_gram12_run16_eq (box5674_12_gram12_run24_eq)))

def box5674_12_gram12 : Tree 12 := .close 29 0x632121306120321021b6b184b291b430b062b932b2914071b031b396b184b0747163b0626032b29140712130b798b498329676937193b932b291
private theorem box5674_12_gram12_checked : box5674_12_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram12_run (by decide +kernel)

def box5674_12_gram10 : Tree 12 := .split 24 0xb184b49881949874b162b932b2917498b1849874b4987498819498747498987474989874403174989874b93243919321 3 9 (-158124953284842) box5674_12_gram11 box5674_12_gram12
private theorem box5674_12_gram10_checked : box5674_12_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram10_run box5674_12_gram10_left_eq box5674_12_gram10_right_eq box5674_12_gram11_checked box5674_12_gram12_checked

def box5674_12_gram4 : Tree 12 := .split 0 0x0 1 9 (67567393683294) box5674_12_gram5 box5674_12_gram10
theorem box5674_12_gram4_checked : box5674_12_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram4_run box5674_12_gram4_left_eq box5674_12_gram4_right_eq box5674_12_gram5_checked box5674_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

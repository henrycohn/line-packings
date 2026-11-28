module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27020_14_start : Option (Grid 12) := box27020_14_startRows.map Grid.ofRows
private theorem box27020_14_start_eq : (some (angleStart row27020Pattern row27020Cuts (208959985835573, 209329421742506))) = box27020_14_start := by decide +kernel

private def box27020_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_start.bind (run row27020Orientation.signs 21 0x50415021215091545491504150212150541096a791545491a781827150212150b195719592759154a152))).map Grid.toRows)
private def box27020_14_gram0_run0 : Option (Grid 12) := box27020_14_gram0_run0Rows.map Grid.ofRows
private theorem box27020_14_gram0_run0_eq : (box27020_14_start.bind (run row27020Orientation.signs 21 0x50415021215091545491504150212150541096a791545491a781827150212150b195719592759154a152)) = box27020_14_gram0_run0 := by decide +kernel

private theorem box27020_14_gram0_run : box27020_14_start.bind (run row27020Orientation.signs 21 0x50415021215091545491504150212150541096a791545491a781827150212150b195719592759154a152) = box27020_14_gram0_run0 :=
  box27020_14_gram0_run0_eq

private def box27020_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram0_run0 0 0 1 7 (-115647656832619) false).map Grid.toRows)
private def box27020_14_gram0_left : Option (Grid 12) := box27020_14_gram0_leftRows.map Grid.ofRows
private theorem box27020_14_gram0_left_eq : splitChild? row27020Orientation.signs box27020_14_gram0_run0 0 0 1 7 (-115647656832619) false = box27020_14_gram0_left := by decide +kernel

private def box27020_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram0_run0 0 0 1 7 (-115647656832619) true).map Grid.toRows)
private def box27020_14_gram0_right : Option (Grid 12) := box27020_14_gram0_rightRows.map Grid.ofRows
private theorem box27020_14_gram0_right_eq : splitChild? row27020Orientation.signs box27020_14_gram0_run0 0 0 1 7 (-115647656832619) true = box27020_14_gram0_right := by decide +kernel

private def box27020_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130))).map Grid.toRows)
private def box27020_14_gram1_run0 : Option (Grid 12) := box27020_14_gram1_run0Rows.map Grid.ofRows
private theorem box27020_14_gram1_run0_eq : (box27020_14_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130)) = box27020_14_gram1_run0 := by decide +kernel

private theorem box27020_14_gram1_run : box27020_14_gram0_left.bind (run row27020Orientation.signs 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130) = box27020_14_gram1_run0 :=
  box27020_14_gram1_run0_eq

def box27020_14_gram1 : Tree 12 := .close 13 0x319491a29352321092a7a28792a6a28621a5a175a78182717130
private theorem box27020_14_gram1_checked : box27020_14_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram1_run (by decide +kernel)

private def box27020_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram0_right.bind (run row27020Orientation.signs 7 0x4210321074959154549121505410))).map Grid.toRows)
private def box27020_14_gram2_run0 : Option (Grid 12) := box27020_14_gram2_run0Rows.map Grid.ofRows
private theorem box27020_14_gram2_run0_eq : (box27020_14_gram0_right.bind (run row27020Orientation.signs 7 0x4210321074959154549121505410)) = box27020_14_gram2_run0 := by decide +kernel

private theorem box27020_14_gram2_run : box27020_14_gram0_right.bind (run row27020Orientation.signs 7 0x4210321074959154549121505410) = box27020_14_gram2_run0 :=
  box27020_14_gram2_run0_eq

private def box27020_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram2_run0 0 0 3 7 (96436964145976) false).map Grid.toRows)
private def box27020_14_gram2_left : Option (Grid 12) := box27020_14_gram2_leftRows.map Grid.ofRows
private theorem box27020_14_gram2_left_eq : splitChild? row27020Orientation.signs box27020_14_gram2_run0 0 0 3 7 (96436964145976) false = box27020_14_gram2_left := by decide +kernel

private def box27020_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram2_run0 0 0 3 7 (96436964145976) true).map Grid.toRows)
private def box27020_14_gram2_right : Option (Grid 12) := box27020_14_gram2_rightRows.map Grid.ofRows
private theorem box27020_14_gram2_right_eq : splitChild? row27020Orientation.signs box27020_14_gram2_run0 0 0 3 7 (96436964145976) true = box27020_14_gram2_right := by decide +kernel

private def box27020_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_14_gram3_run0 : Option (Grid 12) := box27020_14_gram3_run0Rows.map Grid.ofRows
private theorem box27020_14_gram3_run0_eq : (box27020_14_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_14_gram3_run0 := by decide +kernel

private theorem box27020_14_gram3_run : box27020_14_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_14_gram3_run0 :=
  box27020_14_gram3_run0_eq

private def box27020_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram3_run0 0 0 1 7 (-77635043401148) false).map Grid.toRows)
private def box27020_14_gram3_left : Option (Grid 12) := box27020_14_gram3_leftRows.map Grid.ofRows
private theorem box27020_14_gram3_left_eq : splitChild? row27020Orientation.signs box27020_14_gram3_run0 0 0 1 7 (-77635043401148) false = box27020_14_gram3_left := by decide +kernel

private def box27020_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram3_run0 0 0 1 7 (-77635043401148) true).map Grid.toRows)
private def box27020_14_gram3_right : Option (Grid 12) := box27020_14_gram3_rightRows.map Grid.ofRows
private theorem box27020_14_gram3_right_eq : splitChild? row27020Orientation.signs box27020_14_gram3_run0 0 0 1 7 (-77635043401148) true = box27020_14_gram3_right := by decide +kernel

private def box27020_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451))).map Grid.toRows)
private def box27020_14_gram4_run0 : Option (Grid 12) := box27020_14_gram4_run0Rows.map Grid.ofRows
private theorem box27020_14_gram4_run0_eq : (box27020_14_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451)) = box27020_14_gram4_run0 := by decide +kernel

private theorem box27020_14_gram4_run : box27020_14_gram3_left.bind (run row27020Orientation.signs 6 0x96a7b187b286a78182717451) = box27020_14_gram4_run0 :=
  box27020_14_gram4_run0_eq

private def box27020_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram4_run0 0 0 3 7 (62607663202343) false).map Grid.toRows)
private def box27020_14_gram4_left : Option (Grid 12) := box27020_14_gram4_leftRows.map Grid.ofRows
private theorem box27020_14_gram4_left_eq : splitChild? row27020Orientation.signs box27020_14_gram4_run0 0 0 3 7 (62607663202343) false = box27020_14_gram4_left := by decide +kernel

private def box27020_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram4_run0 0 0 3 7 (62607663202343) true).map Grid.toRows)
private def box27020_14_gram4_right : Option (Grid 12) := box27020_14_gram4_rightRows.map Grid.ofRows
private theorem box27020_14_gram4_right_eq : splitChild? row27020Orientation.signs box27020_14_gram4_run0 0 0 3 7 (62607663202343) true = box27020_14_gram4_right := by decide +kernel

private theorem box27020_14_gram5_run : box27020_14_gram4_left.bind (run row27020Orientation.signs 0 0x0) = box27020_14_gram4_left :=
  run_from_zero row27020Orientation.signs 0 box27020_14_gram4_left

private def box27020_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram4_left 0 0 1 7 (-96641350116884) false).map Grid.toRows)
private def box27020_14_gram5_left : Option (Grid 12) := box27020_14_gram5_leftRows.map Grid.ofRows
private theorem box27020_14_gram5_left_eq : splitChild? row27020Orientation.signs box27020_14_gram4_left 0 0 1 7 (-96641350116884) false = box27020_14_gram5_left := by decide +kernel

private def box27020_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram4_left 0 0 1 7 (-96641350116884) true).map Grid.toRows)
private def box27020_14_gram5_right : Option (Grid 12) := box27020_14_gram5_rightRows.map Grid.ofRows
private theorem box27020_14_gram5_right_eq : splitChild? row27020Orientation.signs box27020_14_gram4_left 0 0 1 7 (-96641350116884) true = box27020_14_gram5_right := by decide +kernel

private def box27020_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram5_left.bind (run row27020Orientation.signs 32 0x319491a29372213032b792b6b394b2539352b471934192a7b59792b6b175b394917497a29352b4719341321096a7b597a287b18792b6b28621a5a175a781537182717431))).map Grid.toRows)
private def box27020_14_gram6_run0 : Option (Grid 12) := box27020_14_gram6_run0Rows.map Grid.ofRows
private theorem box27020_14_gram6_run0_eq : (box27020_14_gram5_left.bind (run row27020Orientation.signs 32 0x319491a29372213032b792b6b394b2539352b471934192a7b59792b6b175b394917497a29352b4719341321096a7b597a287b18792b6b28621a5a175a781537182717431)) = box27020_14_gram6_run0 := by decide +kernel

private def box27020_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram6_run0.bind (run row27020Orientation.signs 2 0x319491a2))).map Grid.toRows)
private def box27020_14_gram6_run32 : Option (Grid 12) := box27020_14_gram6_run32Rows.map Grid.ofRows
private theorem box27020_14_gram6_run32_eq : (box27020_14_gram6_run0.bind (run row27020Orientation.signs 2 0x319491a2)) = box27020_14_gram6_run32 := by decide +kernel

private theorem box27020_14_gram6_run : box27020_14_gram5_left.bind (run row27020Orientation.signs 34 0x319491a29372213032b792b6b394b2539352b471934192a7b59792b6b175b394917497a29352b4719341321096a7b597a287b18792b6b28621a5a175a781537182717431) = box27020_14_gram6_run32 :=
  run_from_eq row27020Orientation.signs 32 2 0x319491a29372213032b792b6b394b2539352b471934192a7b59792b6b175b394917497a29352b4719341321096a7b597a287b18792b6b28621a5a175a781537182717431 box27020_14_gram6_run0_eq (box27020_14_gram6_run32_eq)

def box27020_14_gram6 : Tree 12 := .close 34 0x319491a29372213032b792b6b394b2539352b471934192a7b59792b6b175b394917497a29352b4719341321096a7b597a287b18792b6b28621a5a175a781537182717431
private theorem box27020_14_gram6_checked : box27020_14_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram6_run (by decide +kernel)

private def box27020_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram5_right.bind (run row27020Orientation.signs 27 0x321032b721b7b175b174b354b2535491b450b540b39493719751b05193415041b597b495b1749174b072547197517451974174317031))).map Grid.toRows)
private def box27020_14_gram7_run0 : Option (Grid 12) := box27020_14_gram7_run0Rows.map Grid.ofRows
private theorem box27020_14_gram7_run0_eq : (box27020_14_gram5_right.bind (run row27020Orientation.signs 27 0x321032b721b7b175b174b354b2535491b450b540b39493719751b05193415041b597b495b1749174b072547197517451974174317031)) = box27020_14_gram7_run0 := by decide +kernel

private theorem box27020_14_gram7_run : box27020_14_gram5_right.bind (run row27020Orientation.signs 27 0x321032b721b7b175b174b354b2535491b450b540b39493719751b05193415041b597b495b1749174b072547197517451974174317031) = box27020_14_gram7_run0 :=
  box27020_14_gram7_run0_eq

def box27020_14_gram7 : Tree 12 := .close 27 0x321032b721b7b175b174b354b2535491b450b540b39493719751b05193415041b597b495b1749174b072547197517451974174317031
private theorem box27020_14_gram7_checked : box27020_14_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_14_gram7_run (by decide +kernel)

def box27020_14_gram5 : Tree 12 := .split 0 0x0 1 7 (-96641350116884) box27020_14_gram6 box27020_14_gram7
private theorem box27020_14_gram5_checked : box27020_14_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_14_gram5_run box27020_14_gram5_left_eq box27020_14_gram5_right_eq box27020_14_gram6_checked box27020_14_gram7_checked

private def box27020_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram4_right.bind (run row27020Orientation.signs 32 0x9143a7929352502192b6b2539253b597b394b5739753b453b3529352934190413210b59792b6b4959753b372b253935242312130321092b6b3752130b59797533271))).map Grid.toRows)
private def box27020_14_gram8_run0 : Option (Grid 12) := box27020_14_gram8_run0Rows.map Grid.ofRows
private theorem box27020_14_gram8_run0_eq : (box27020_14_gram4_right.bind (run row27020Orientation.signs 32 0x9143a7929352502192b6b2539253b597b394b5739753b453b3529352934190413210b59792b6b4959753b372b253935242312130321092b6b3752130b59797533271)) = box27020_14_gram8_run0 := by decide +kernel

private def box27020_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram8_run0.bind (run row27020Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27020_14_gram8_run32 : Option (Grid 12) := box27020_14_gram8_run32Rows.map Grid.ofRows
private theorem box27020_14_gram8_run32_eq : (box27020_14_gram8_run0.bind (run row27020Orientation.signs 1 0x9143)) = box27020_14_gram8_run32 := by decide +kernel

private theorem box27020_14_gram8_run : box27020_14_gram4_right.bind (run row27020Orientation.signs 33 0x9143a7929352502192b6b2539253b597b394b5739753b453b3529352934190413210b59792b6b4959753b372b253935242312130321092b6b3752130b59797533271) = box27020_14_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 1 0x9143a7929352502192b6b2539253b597b394b5739753b453b3529352934190413210b59792b6b4959753b372b253935242312130321092b6b3752130b59797533271 box27020_14_gram8_run0_eq (box27020_14_gram8_run32_eq)

private def box27020_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram8_run32 0 0 1 7 (-96641350116884) false).map Grid.toRows)
private def box27020_14_gram8_left : Option (Grid 12) := box27020_14_gram8_leftRows.map Grid.ofRows
private theorem box27020_14_gram8_left_eq : splitChild? row27020Orientation.signs box27020_14_gram8_run32 0 0 1 7 (-96641350116884) false = box27020_14_gram8_left := by decide +kernel

private def box27020_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram8_run32 0 0 1 7 (-96641350116884) true).map Grid.toRows)
private def box27020_14_gram8_right : Option (Grid 12) := box27020_14_gram8_rightRows.map Grid.ofRows
private theorem box27020_14_gram8_right_eq : splitChild? row27020Orientation.signs box27020_14_gram8_run32 0 0 1 7 (-96641350116884) true = box27020_14_gram8_right := by decide +kernel

private def box27020_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram8_left.bind (run row27020Orientation.signs 31 0x91729732913293412130321092b69753914391a293729341534121305410321096a792a7a287a1752173975391435043a781547182713271745193417431))).map Grid.toRows)
private def box27020_14_gram9_run0 : Option (Grid 12) := box27020_14_gram9_run0Rows.map Grid.ofRows
private theorem box27020_14_gram9_run0_eq : (box27020_14_gram8_left.bind (run row27020Orientation.signs 31 0x91729732913293412130321092b69753914391a293729341534121305410321096a792a7a287a1752173975391435043a781547182713271745193417431)) = box27020_14_gram9_run0 := by decide +kernel

private theorem box27020_14_gram9_run : box27020_14_gram8_left.bind (run row27020Orientation.signs 31 0x91729732913293412130321092b69753914391a293729341534121305410321096a792a7a287a1752173975391435043a781547182713271745193417431) = box27020_14_gram9_run0 :=
  box27020_14_gram9_run0_eq

def box27020_14_gram9 : Tree 12 := .close 31 0x91729732913293412130321092b69753914391a293729341534121305410321096a792a7a287a1752173975391435043a781547182713271745193417431
private theorem box27020_14_gram9_checked : box27020_14_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram9_run (by decide +kernel)

private def box27020_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram8_right.bind (run row27020Orientation.signs 3 0x925393419175))).map Grid.toRows)
private def box27020_14_gram10_run0 : Option (Grid 12) := box27020_14_gram10_run0Rows.map Grid.ofRows
private theorem box27020_14_gram10_run0_eq : (box27020_14_gram8_right.bind (run row27020Orientation.signs 3 0x925393419175)) = box27020_14_gram10_run0 := by decide +kernel

private theorem box27020_14_gram10_run : box27020_14_gram8_right.bind (run row27020Orientation.signs 3 0x925393419175) = box27020_14_gram10_run0 :=
  box27020_14_gram10_run0_eq

private def box27020_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram10_run0 0 0 3 7 (79522313674159) false).map Grid.toRows)
private def box27020_14_gram10_left : Option (Grid 12) := box27020_14_gram10_leftRows.map Grid.ofRows
private theorem box27020_14_gram10_left_eq : splitChild? row27020Orientation.signs box27020_14_gram10_run0 0 0 3 7 (79522313674159) false = box27020_14_gram10_left := by decide +kernel

private def box27020_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram10_run0 0 0 3 7 (79522313674159) true).map Grid.toRows)
private def box27020_14_gram10_right : Option (Grid 12) := box27020_14_gram10_rightRows.map Grid.ofRows
private theorem box27020_14_gram10_right_eq : splitChild? row27020Orientation.signs box27020_14_gram10_run0 0 0 3 7 (79522313674159) true = box27020_14_gram10_right := by decide +kernel

private def box27020_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram10_left.bind (run row27020Orientation.signs 18 0x907290429271903197214230213042b732b7b39491749753b45392539352537174317031))).map Grid.toRows)
private def box27020_14_gram11_run0 : Option (Grid 12) := box27020_14_gram11_run0Rows.map Grid.ofRows
private theorem box27020_14_gram11_run0_eq : (box27020_14_gram10_left.bind (run row27020Orientation.signs 18 0x907290429271903197214230213042b732b7b39491749753b45392539352537174317031)) = box27020_14_gram11_run0 := by decide +kernel

private theorem box27020_14_gram11_run : box27020_14_gram10_left.bind (run row27020Orientation.signs 18 0x907290429271903197214230213042b732b7b39491749753b45392539352537174317031) = box27020_14_gram11_run0 :=
  box27020_14_gram11_run0_eq

def box27020_14_gram11 : Tree 12 := .close 18 0x907290429271903197214230213042b732b7b39491749753b45392539352537174317031
private theorem box27020_14_gram11_checked : box27020_14_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram11_run (by decide +kernel)

private def box27020_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram10_right.bind (run row27020Orientation.signs 8 0x31949372927121309174975332717431))).map Grid.toRows)
private def box27020_14_gram12_run0 : Option (Grid 12) := box27020_14_gram12_run0Rows.map Grid.ofRows
private theorem box27020_14_gram12_run0_eq : (box27020_14_gram10_right.bind (run row27020Orientation.signs 8 0x31949372927121309174975332717431)) = box27020_14_gram12_run0 := by decide +kernel

private theorem box27020_14_gram12_run : box27020_14_gram10_right.bind (run row27020Orientation.signs 8 0x31949372927121309174975332717431) = box27020_14_gram12_run0 :=
  box27020_14_gram12_run0_eq

def box27020_14_gram12 : Tree 12 := .close 8 0x31949372927121309174975332717431
private theorem box27020_14_gram12_checked : box27020_14_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box27020_14_gram12_run (by decide +kernel)

def box27020_14_gram10 : Tree 12 := .split 3 0x925393419175 3 7 (79522313674159) box27020_14_gram11 box27020_14_gram12
private theorem box27020_14_gram10_checked : box27020_14_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box27020_14_gram10_run box27020_14_gram10_left_eq box27020_14_gram10_right_eq box27020_14_gram11_checked box27020_14_gram12_checked

def box27020_14_gram8 : Tree 12 := .split 33 0x9143a7929352502192b6b2539253b597b394b5739753b453b3529352934190413210b59792b6b4959753b372b253935242312130321092b6b3752130b59797533271 1 7 (-96641350116884) box27020_14_gram9 box27020_14_gram10
private theorem box27020_14_gram8_checked : box27020_14_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_14_gram8_run box27020_14_gram8_left_eq box27020_14_gram8_right_eq box27020_14_gram9_checked box27020_14_gram10_checked

def box27020_14_gram4 : Tree 12 := .split 6 0x96a7b187b286a78182717451 3 7 (62607663202343) box27020_14_gram5 box27020_14_gram8
private theorem box27020_14_gram4_checked : box27020_14_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_14_gram4_run box27020_14_gram4_left_eq box27020_14_gram4_right_eq box27020_14_gram5_checked box27020_14_gram8_checked

private def box27020_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram3_right.bind (run row27020Orientation.signs 32 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b37254919371975174519341734153412150b59792b6b3949174b2535491937197517451934153415041b597b39491745491937197519341b49591745471975174517431))).map Grid.toRows)
private def box27020_14_gram13_run0 : Option (Grid 12) := box27020_14_gram13_run0Rows.map Grid.ofRows
private theorem box27020_14_gram13_run0_eq : (box27020_14_gram3_right.bind (run row27020Orientation.signs 32 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b37254919371975174519341734153412150b59792b6b3949174b2535491937197517451934153415041b597b39491745491937197519341b49591745471975174517431)) = box27020_14_gram13_run0 := by decide +kernel

private def box27020_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram13_run0.bind (run row27020Orientation.signs 32 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b3725491))).map Grid.toRows)
private def box27020_14_gram13_run32 : Option (Grid 12) := box27020_14_gram13_run32Rows.map Grid.ofRows
private theorem box27020_14_gram13_run32_eq : (box27020_14_gram13_run0.bind (run row27020Orientation.signs 32 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b3725491)) = box27020_14_gram13_run32 := by decide +kernel

private def box27020_14_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram13_run32.bind (run row27020Orientation.signs 5 0x97329271934173213240))).map Grid.toRows)
private def box27020_14_gram13_run64 : Option (Grid 12) := box27020_14_gram13_run64Rows.map Grid.ofRows
private theorem box27020_14_gram13_run64_eq : (box27020_14_gram13_run32.bind (run row27020Orientation.signs 5 0x97329271934173213240)) = box27020_14_gram13_run64 := by decide +kernel

private theorem box27020_14_gram13_run : box27020_14_gram3_right.bind (run row27020Orientation.signs 69 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b37254919371975174519341734153412150b59792b6b3949174b2535491937197517451934153415041b597b39491745491937197519341b49591745471975174517431) = box27020_14_gram13_run64 :=
  run_from_eq row27020Orientation.signs 32 37 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b37254919371975174519341734153412150b59792b6b3949174b2535491937197517451934153415041b597b39491745491937197519341b49591745471975174517431 box27020_14_gram13_run0_eq (run_from_eq row27020Orientation.signs 32 5 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b3725491 box27020_14_gram13_run32_eq (box27020_14_gram13_run64_eq))

def box27020_14_gram13 : Tree 12 := .close 69 0x97329271934173213240214042302130321042b732b721b7b175b394b1949174b4539372b352549174519341734153414231972121303210b5973295b3949174b453b2539253b37254919371975174519341734153412150b59792b6b3949174b2535491937197517451934153415041b597b39491745491937197519341b49591745471975174517431
private theorem box27020_14_gram13_checked : box27020_14_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27020_14_gram13_run (by decide +kernel)

def box27020_14_gram3 : Tree 12 := .split 1 0xb387 1 7 (-77635043401148) box27020_14_gram4 box27020_14_gram13
private theorem box27020_14_gram3_checked : box27020_14_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_14_gram3_run box27020_14_gram3_left_eq box27020_14_gram3_right_eq box27020_14_gram4_checked box27020_14_gram13_checked

private def box27020_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram2_right.bind (run row27020Orientation.signs 6 0xb37596a7b5979375a7533271))).map Grid.toRows)
private def box27020_14_gram14_run0 : Option (Grid 12) := box27020_14_gram14_run0Rows.map Grid.ofRows
private theorem box27020_14_gram14_run0_eq : (box27020_14_gram2_right.bind (run row27020Orientation.signs 6 0xb37596a7b5979375a7533271)) = box27020_14_gram14_run0 := by decide +kernel

private theorem box27020_14_gram14_run : box27020_14_gram2_right.bind (run row27020Orientation.signs 6 0xb37596a7b5979375a7533271) = box27020_14_gram14_run0 :=
  box27020_14_gram14_run0_eq

private def box27020_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram14_run0 0 0 1 7 (-77635043401148) false).map Grid.toRows)
private def box27020_14_gram14_left : Option (Grid 12) := box27020_14_gram14_leftRows.map Grid.ofRows
private theorem box27020_14_gram14_left_eq : splitChild? row27020Orientation.signs box27020_14_gram14_run0 0 0 1 7 (-77635043401148) false = box27020_14_gram14_left := by decide +kernel

private def box27020_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram14_run0 0 0 1 7 (-77635043401148) true).map Grid.toRows)
private def box27020_14_gram14_right : Option (Grid 12) := box27020_14_gram14_rightRows.map Grid.ofRows
private theorem box27020_14_gram14_right_eq : splitChild? row27020Orientation.signs box27020_14_gram14_run0 0 0 1 7 (-77635043401148) true = box27020_14_gram14_right := by decide +kernel

private def box27020_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram14_left.bind (run row27020Orientation.signs 24 0x97329271972173212130321092b691749753b2539253b372742173215321423021303210b28621734253327173417431))).map Grid.toRows)
private def box27020_14_gram15_run0 : Option (Grid 12) := box27020_14_gram15_run0Rows.map Grid.ofRows
private theorem box27020_14_gram15_run0_eq : (box27020_14_gram14_left.bind (run row27020Orientation.signs 24 0x97329271972173212130321092b691749753b2539253b372742173215321423021303210b28621734253327173417431)) = box27020_14_gram15_run0 := by decide +kernel

private theorem box27020_14_gram15_run : box27020_14_gram14_left.bind (run row27020Orientation.signs 24 0x97329271972173212130321092b691749753b2539253b372742173215321423021303210b28621734253327173417431) = box27020_14_gram15_run0 :=
  box27020_14_gram15_run0_eq

def box27020_14_gram15 : Tree 12 := .close 24 0x97329271972173212130321092b691749753b2539253b372742173215321423021303210b28621734253327173417431
private theorem box27020_14_gram15_checked : box27020_14_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram15_run (by decide +kernel)

private def box27020_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram14_right.bind (run row27020Orientation.signs 23 0xb253b3957395935292b6b253b395935292b6b2533210b395b2812150b375b1755041b59792535491975193419175))).map Grid.toRows)
private def box27020_14_gram16_run0 : Option (Grid 12) := box27020_14_gram16_run0Rows.map Grid.ofRows
private theorem box27020_14_gram16_run0_eq : (box27020_14_gram14_right.bind (run row27020Orientation.signs 23 0xb253b3957395935292b6b253b395935292b6b2533210b395b2812150b375b1755041b59792535491975193419175)) = box27020_14_gram16_run0 := by decide +kernel

private theorem box27020_14_gram16_run : box27020_14_gram14_right.bind (run row27020Orientation.signs 23 0xb253b3957395935292b6b253b395935292b6b2533210b395b2812150b375b1755041b59792535491975193419175) = box27020_14_gram16_run0 :=
  box27020_14_gram16_run0_eq

private def box27020_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram16_run0 0 0 3 7 (128830481861236) false).map Grid.toRows)
private def box27020_14_gram16_left : Option (Grid 12) := box27020_14_gram16_leftRows.map Grid.ofRows
private theorem box27020_14_gram16_left_eq : splitChild? row27020Orientation.signs box27020_14_gram16_run0 0 0 3 7 (128830481861236) false = box27020_14_gram16_left := by decide +kernel

private def box27020_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_14_gram16_run0 0 0 3 7 (128830481861236) true).map Grid.toRows)
private def box27020_14_gram16_right : Option (Grid 12) := box27020_14_gram16_rightRows.map Grid.ofRows
private theorem box27020_14_gram16_right_eq : splitChild? row27020Orientation.signs box27020_14_gram16_run0 0 0 3 7 (128830481861236) true = box27020_14_gram16_right := by decide +kernel

private def box27020_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram16_left.bind (run row27020Orientation.signs 16 0x97323291927197212130321021b792b63295b253b182b37292b68273b253b372))).map Grid.toRows)
private def box27020_14_gram17_run0 : Option (Grid 12) := box27020_14_gram17_run0Rows.map Grid.ofRows
private theorem box27020_14_gram17_run0_eq : (box27020_14_gram16_left.bind (run row27020Orientation.signs 16 0x97323291927197212130321021b792b63295b253b182b37292b68273b253b372)) = box27020_14_gram17_run0 := by decide +kernel

private theorem box27020_14_gram17_run : box27020_14_gram16_left.bind (run row27020Orientation.signs 16 0x97323291927197212130321021b792b63295b253b182b37292b68273b253b372) = box27020_14_gram17_run0 :=
  box27020_14_gram17_run0_eq

def box27020_14_gram17 : Tree 12 := .close 16 0x97323291927197212130321021b792b63295b253b182b37292b68273b253b372
private theorem box27020_14_gram17_checked : box27020_14_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27020_14_gram17_run (by decide +kernel)

private def box27020_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_14_gram16_right.bind (run row27020Orientation.signs 9 0x32103297219792b693759753b253b3723271))).map Grid.toRows)
private def box27020_14_gram18_run0 : Option (Grid 12) := box27020_14_gram18_run0Rows.map Grid.ofRows
private theorem box27020_14_gram18_run0_eq : (box27020_14_gram16_right.bind (run row27020Orientation.signs 9 0x32103297219792b693759753b253b3723271)) = box27020_14_gram18_run0 := by decide +kernel

private theorem box27020_14_gram18_run : box27020_14_gram16_right.bind (run row27020Orientation.signs 9 0x32103297219792b693759753b253b3723271) = box27020_14_gram18_run0 :=
  box27020_14_gram18_run0_eq

def box27020_14_gram18 : Tree 12 := .close 9 0x32103297219792b693759753b253b3723271
private theorem box27020_14_gram18_checked : box27020_14_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box27020_14_gram18_run (by decide +kernel)

def box27020_14_gram16 : Tree 12 := .split 23 0xb253b3957395935292b6b253b395935292b6b2533210b395b2812150b375b1755041b59792535491975193419175 3 7 (128830481861236) box27020_14_gram17 box27020_14_gram18
private theorem box27020_14_gram16_checked : box27020_14_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27020_14_gram16_run box27020_14_gram16_left_eq box27020_14_gram16_right_eq box27020_14_gram17_checked box27020_14_gram18_checked

def box27020_14_gram14 : Tree 12 := .split 6 0xb37596a7b5979375a7533271 1 7 (-77635043401148) box27020_14_gram15 box27020_14_gram16
private theorem box27020_14_gram14_checked : box27020_14_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_14_gram14_run box27020_14_gram14_left_eq box27020_14_gram14_right_eq box27020_14_gram15_checked box27020_14_gram16_checked

def box27020_14_gram2 : Tree 12 := .split 7 0x4210321074959154549121505410 3 7 (96436964145976) box27020_14_gram3 box27020_14_gram14
private theorem box27020_14_gram2_checked : box27020_14_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_14_gram2_run box27020_14_gram2_left_eq box27020_14_gram2_right_eq box27020_14_gram3_checked box27020_14_gram14_checked

def box27020_14_gram0 : Tree 12 := .split 21 0x50415021215091545491504150212150541096a791545491a781827150212150b195719592759154a152 1 7 (-115647656832619) box27020_14_gram1 box27020_14_gram2
private theorem box27020_14_gram0_checked : box27020_14_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_14_start = true :=
  Tree.checkToFrom_split_eq box27020_14_gram0_run box27020_14_gram0_left_eq box27020_14_gram0_right_eq box27020_14_gram1_checked box27020_14_gram2_checked

def box27020_14 : CoherenceTree 12 := .box box27020_14_gram0

theorem box27020_14_checked : box27020_14.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27020_14_gram0)
    box27020_14_start_eq box27020_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

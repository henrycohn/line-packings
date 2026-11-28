module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box09.Bounds

/-! # Gram checks for row 21110 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_9_gram5_run : box21110_9_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_9_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_9_gram4_left

private def box21110_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_left 0 0 1 2 (83508573173160) false).map Grid.toRows)
private def box21110_9_gram5_left : Option (Grid 12) := box21110_9_gram5_leftRows.map Grid.ofRows
private theorem box21110_9_gram5_left_eq : splitChild? row21110Orientation.signs box21110_9_gram4_left 0 0 1 2 (83508573173160) false = box21110_9_gram5_left := by decide +kernel

private def box21110_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_left 0 0 1 2 (83508573173160) true).map Grid.toRows)
private def box21110_9_gram5_right : Option (Grid 12) := box21110_9_gram5_rightRows.map Grid.ofRows
private theorem box21110_9_gram5_right_eq : splitChild? row21110Orientation.signs box21110_9_gram4_left 0 0 1 2 (83508573173160) true = box21110_9_gram5_right := by decide +kernel

private def box21110_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram5_left.bind (run row21110Orientation.signs 11 0x54102153532150213210215353213210215353213210))).map Grid.toRows)
private def box21110_9_gram6_run0 : Option (Grid 12) := box21110_9_gram6_run0Rows.map Grid.ofRows
private theorem box21110_9_gram6_run0_eq : (box21110_9_gram5_left.bind (run row21110Orientation.signs 11 0x54102153532150213210215353213210215353213210)) = box21110_9_gram6_run0 := by decide +kernel

private theorem box21110_9_gram6_run : box21110_9_gram5_left.bind (run row21110Orientation.signs 11 0x54102153532150213210215353213210215353213210) = box21110_9_gram6_run0 :=
  box21110_9_gram6_run0_eq

private def box21110_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram6_run0 0 0 0 7 (147745639609418) false).map Grid.toRows)
private def box21110_9_gram6_left : Option (Grid 12) := box21110_9_gram6_leftRows.map Grid.ofRows
private theorem box21110_9_gram6_left_eq : splitChild? row21110Orientation.signs box21110_9_gram6_run0 0 0 0 7 (147745639609418) false = box21110_9_gram6_left := by decide +kernel

private def box21110_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram6_run0 0 0 0 7 (147745639609418) true).map Grid.toRows)
private def box21110_9_gram6_right : Option (Grid 12) := box21110_9_gram6_rightRows.map Grid.ofRows
private theorem box21110_9_gram6_right_eq : splitChild? row21110Orientation.signs box21110_9_gram6_run0 0 0 0 7 (147745639609418) true = box21110_9_gram6_right := by decide +kernel

private def box21110_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram6_left.bind (run row21110Orientation.signs 32 0x9076964090769640907696409076964090766543762196406340614090767621964060526543634061406052904171946543913263409273925360529573745365437351745075207120))).map Grid.toRows)
private def box21110_9_gram7_run0 : Option (Grid 12) := box21110_9_gram7_run0Rows.map Grid.ofRows
private theorem box21110_9_gram7_run0_eq : (box21110_9_gram6_left.bind (run row21110Orientation.signs 32 0x9076964090769640907696409076964090766543762196406340614090767621964060526543634061406052904171946543913263409273925360529573745365437351745075207120)) = box21110_9_gram7_run0 := by decide +kernel

private def box21110_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram7_run0.bind (run row21110Orientation.signs 5 0x90769640907696409076))).map Grid.toRows)
private def box21110_9_gram7_run32 : Option (Grid 12) := box21110_9_gram7_run32Rows.map Grid.ofRows
private theorem box21110_9_gram7_run32_eq : (box21110_9_gram7_run0.bind (run row21110Orientation.signs 5 0x90769640907696409076)) = box21110_9_gram7_run32 := by decide +kernel

private theorem box21110_9_gram7_run : box21110_9_gram6_left.bind (run row21110Orientation.signs 37 0x9076964090769640907696409076964090766543762196406340614090767621964060526543634061406052904171946543913263409273925360529573745365437351745075207120) = box21110_9_gram7_run32 :=
  run_from_eq row21110Orientation.signs 32 5 0x9076964090769640907696409076964090766543762196406340614090767621964060526543634061406052904171946543913263409273925360529573745365437351745075207120 box21110_9_gram7_run0_eq (box21110_9_gram7_run32_eq)

private def box21110_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram7_run32 0 0 1 2 (68257064550801) false).map Grid.toRows)
private def box21110_9_gram7_left : Option (Grid 12) := box21110_9_gram7_leftRows.map Grid.ofRows
private theorem box21110_9_gram7_left_eq : splitChild? row21110Orientation.signs box21110_9_gram7_run32 0 0 1 2 (68257064550801) false = box21110_9_gram7_left := by decide +kernel

private def box21110_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram7_run32 0 0 1 2 (68257064550801) true).map Grid.toRows)
private def box21110_9_gram7_right : Option (Grid 12) := box21110_9_gram7_rightRows.map Grid.ofRows
private theorem box21110_9_gram7_right_eq : splitChild? row21110Orientation.signs box21110_9_gram7_run32 0 0 1 2 (68257064550801) true = box21110_9_gram7_right := by decide +kernel

private def box21110_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram7_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_9_gram8_run0 : Option (Grid 12) := box21110_9_gram8_run0Rows.map Grid.ofRows
private theorem box21110_9_gram8_run0_eq : (box21110_9_gram7_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_9_gram8_run0 := by decide +kernel

private theorem box21110_9_gram8_run : box21110_9_gram7_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_9_gram8_run0 :=
  box21110_9_gram8_run0_eq

def box21110_9_gram8 : Tree 12 := .close 2 0x31203251
private theorem box21110_9_gram8_checked : box21110_9_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram8_run (by decide +kernel)

private def box21110_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram7_right.bind (run row21110Orientation.signs 32 0x94709076748570948573907376217690749073909640934061409076719473646072764276907490964063409076748574536052764285327532827154318231423176216521732153219640712042103210))).map Grid.toRows)
private def box21110_9_gram9_run0 : Option (Grid 12) := box21110_9_gram9_run0Rows.map Grid.ofRows
private theorem box21110_9_gram9_run0_eq : (box21110_9_gram7_right.bind (run row21110Orientation.signs 32 0x94709076748570948573907376217690749073909640934061409076719473646072764276907490964063409076748574536052764285327532827154318231423176216521732153219640712042103210)) = box21110_9_gram9_run0 := by decide +kernel

private def box21110_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram9_run0.bind (run row21110Orientation.signs 9 0x947090767485709485739073762176907490))).map Grid.toRows)
private def box21110_9_gram9_run32 : Option (Grid 12) := box21110_9_gram9_run32Rows.map Grid.ofRows
private theorem box21110_9_gram9_run32_eq : (box21110_9_gram9_run0.bind (run row21110Orientation.signs 9 0x947090767485709485739073762176907490)) = box21110_9_gram9_run32 := by decide +kernel

private theorem box21110_9_gram9_run : box21110_9_gram7_right.bind (run row21110Orientation.signs 41 0x94709076748570948573907376217690749073909640934061409076719473646072764276907490964063409076748574536052764285327532827154318231423176216521732153219640712042103210) = box21110_9_gram9_run32 :=
  run_from_eq row21110Orientation.signs 32 9 0x94709076748570948573907376217690749073909640934061409076719473646072764276907490964063409076748574536052764285327532827154318231423176216521732153219640712042103210 box21110_9_gram9_run0_eq (box21110_9_gram9_run32_eq)

def box21110_9_gram9 : Tree 12 := .close 41 0x94709076748570948573907376217690749073909640934061409076719473646072764276907490964063409076748574536052764285327532827154318231423176216521732153219640712042103210
private theorem box21110_9_gram9_checked : box21110_9_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box21110_9_gram9_run (by decide +kernel)

def box21110_9_gram7 : Tree 12 := .split 37 0x9076964090769640907696409076964090766543762196406340614090767621964060526543634061406052904171946543913263409273925360529573745365437351745075207120 1 2 (68257064550801) box21110_9_gram8 box21110_9_gram9
private theorem box21110_9_gram7_checked : box21110_9_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box21110_9_gram7_run box21110_9_gram7_left_eq box21110_9_gram7_right_eq box21110_9_gram8_checked box21110_9_gram9_checked

private theorem box21110_9_gram10_run : box21110_9_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_9_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_9_gram6_right

private def box21110_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram6_right 0 0 1 2 (68257064550801) false).map Grid.toRows)
private def box21110_9_gram10_left : Option (Grid 12) := box21110_9_gram10_leftRows.map Grid.ofRows
private theorem box21110_9_gram10_left_eq : splitChild? row21110Orientation.signs box21110_9_gram6_right 0 0 1 2 (68257064550801) false = box21110_9_gram10_left := by decide +kernel

private def box21110_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram6_right 0 0 1 2 (68257064550801) true).map Grid.toRows)
private def box21110_9_gram10_right : Option (Grid 12) := box21110_9_gram10_rightRows.map Grid.ofRows
private theorem box21110_9_gram10_right_eq : splitChild? row21110Orientation.signs box21110_9_gram6_right 0 0 1 2 (68257064550801) true = box21110_9_gram10_right := by decide +kernel

private def box21110_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram10_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_9_gram11_run0 : Option (Grid 12) := box21110_9_gram11_run0Rows.map Grid.ofRows
private theorem box21110_9_gram11_run0_eq : (box21110_9_gram10_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_9_gram11_run0 := by decide +kernel

private theorem box21110_9_gram11_run : box21110_9_gram10_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_9_gram11_run0 :=
  box21110_9_gram11_run0_eq

def box21110_9_gram11 : Tree 12 := .close 2 0x31203251
private theorem box21110_9_gram11_checked : box21110_9_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram11_run (by decide +kernel)

private def box21110_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram10_right.bind (run row21110Orientation.signs 23 0x605290766543a05190417621964063406140a1546052904291325410927392536543732153215021712042103210))).map Grid.toRows)
private def box21110_9_gram12_run0 : Option (Grid 12) := box21110_9_gram12_run0Rows.map Grid.ofRows
private theorem box21110_9_gram12_run0_eq : (box21110_9_gram10_right.bind (run row21110Orientation.signs 23 0x605290766543a05190417621964063406140a1546052904291325410927392536543732153215021712042103210)) = box21110_9_gram12_run0 := by decide +kernel

private theorem box21110_9_gram12_run : box21110_9_gram10_right.bind (run row21110Orientation.signs 23 0x605290766543a05190417621964063406140a1546052904291325410927392536543732153215021712042103210) = box21110_9_gram12_run0 :=
  box21110_9_gram12_run0_eq

private def box21110_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram12_run0 0 0 0 7 (157701740042488) false).map Grid.toRows)
private def box21110_9_gram12_left : Option (Grid 12) := box21110_9_gram12_leftRows.map Grid.ofRows
private theorem box21110_9_gram12_left_eq : splitChild? row21110Orientation.signs box21110_9_gram12_run0 0 0 0 7 (157701740042488) false = box21110_9_gram12_left := by decide +kernel

private def box21110_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram12_run0 0 0 0 7 (157701740042488) true).map Grid.toRows)
private def box21110_9_gram12_right : Option (Grid 12) := box21110_9_gram12_rightRows.map Grid.ofRows
private theorem box21110_9_gram12_right_eq : splitChild? row21110Orientation.signs box21110_9_gram12_run0 0 0 0 7 (157701740042488) true = box21110_9_gram12_right := by decide +kernel

private def box21110_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram12_left.bind (run row21110Orientation.signs 32 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a49074907390964093407340914061409076a054b072607276217690a49074907460964061409076a4956072953276909640907692738571762173219640954061407120))).map Grid.toRows)
private def box21110_9_gram13_run0 : Option (Grid 12) := box21110_9_gram13_run0Rows.map Grid.ofRows
private theorem box21110_9_gram13_run0_eq : (box21110_9_gram12_left.bind (run row21110Orientation.signs 32 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a49074907390964093407340914061409076a054b072607276217690a49074907460964061409076a4956072953276909640907692738571762173219640954061407120)) = box21110_9_gram13_run0 := by decide +kernel

private def box21110_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram13_run0.bind (run row21110Orientation.signs 32 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a4907490))).map Grid.toRows)
private def box21110_9_gram13_run32 : Option (Grid 12) := box21110_9_gram13_run32Rows.map Grid.ofRows
private theorem box21110_9_gram13_run32_eq : (box21110_9_gram13_run0.bind (run row21110Orientation.signs 32 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a4907490)) = box21110_9_gram13_run32 := by decide +kernel

private def box21110_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram13_run32.bind (run row21110Orientation.signs 11 0xa0b6b086b0848064a0546072a6907690a49084609640))).map Grid.toRows)
private def box21110_9_gram13_run64 : Option (Grid 12) := box21110_9_gram13_run64Rows.map Grid.ofRows
private theorem box21110_9_gram13_run64_eq : (box21110_9_gram13_run32.bind (run row21110Orientation.signs 11 0xa0b6b086b0848064a0546072a6907690a49084609640)) = box21110_9_gram13_run64 := by decide +kernel

private theorem box21110_9_gram13_run : box21110_9_gram12_left.bind (run row21110Orientation.signs 75 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a49074907390964093407340914061409076a054b072607276217690a49074907460964061409076a4956072953276909640907692738571762173219640954061407120) = box21110_9_gram13_run64 :=
  run_from_eq row21110Orientation.signs 32 43 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a49074907390964093407340914061409076a054b072607276217690a49074907460964061409076a4956072953276909640907692738571762173219640954061407120 box21110_9_gram13_run0_eq (run_from_eq row21110Orientation.signs 32 11 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a4907490 box21110_9_gram13_run32_eq (box21110_9_gram13_run64_eq))

def box21110_9_gram13 : Tree 12 := .close 75 0xa0b6b086b0848064a0546072a6907690a49084609640864086baa6b88697a8b6b4869076a854a054607298417621a6907690a49096408640854091406140869790768475a054807360727532984176217690a49074907390964093407340914061409076a054b072607276217690a49074907460964061409076a4956072953276909640907692738571762173219640954061407120
private theorem box21110_9_gram13_checked : box21110_9_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram13_run (by decide +kernel)

private def box21110_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram12_right.bind (run row21110Orientation.signs 6 0x964090767621964061407120))).map Grid.toRows)
private def box21110_9_gram14_run0 : Option (Grid 12) := box21110_9_gram14_run0Rows.map Grid.ofRows
private theorem box21110_9_gram14_run0_eq : (box21110_9_gram12_right.bind (run row21110Orientation.signs 6 0x964090767621964061407120)) = box21110_9_gram14_run0 := by decide +kernel

private theorem box21110_9_gram14_run : box21110_9_gram12_right.bind (run row21110Orientation.signs 6 0x964090767621964061407120) = box21110_9_gram14_run0 :=
  box21110_9_gram14_run0_eq

private def box21110_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram14_run0 0 0 1 2 (75882818861980) false).map Grid.toRows)
private def box21110_9_gram14_left : Option (Grid 12) := box21110_9_gram14_leftRows.map Grid.ofRows
private theorem box21110_9_gram14_left_eq : splitChild? row21110Orientation.signs box21110_9_gram14_run0 0 0 1 2 (75882818861980) false = box21110_9_gram14_left := by decide +kernel

private def box21110_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram14_run0 0 0 1 2 (75882818861980) true).map Grid.toRows)
private def box21110_9_gram14_right : Option (Grid 12) := box21110_9_gram14_rightRows.map Grid.ofRows
private theorem box21110_9_gram14_right_eq : splitChild? row21110Orientation.signs box21110_9_gram14_run0 0 0 1 2 (75882818861980) true = box21110_9_gram14_right := by decide +kernel

private def box21110_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram14_left.bind (run row21110Orientation.signs 32 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690a490964061409076a354a054654360527621a490a35096406340614054109076a054654363526052654281328271a45154314231762165215321502171203210))).map Grid.toRows)
private def box21110_9_gram15_run0 : Option (Grid 12) := box21110_9_gram15_run0Rows.map Grid.ofRows
private theorem box21110_9_gram15_run0_eq : (box21110_9_gram14_left.bind (run row21110Orientation.signs 32 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690a490964061409076a354a054654360527621a490a35096406340614054109076a054654363526052654281328271a45154314231762165215321502171203210)) = box21110_9_gram15_run0 := by decide +kernel

private def box21110_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram15_run0.bind (run row21110Orientation.signs 27 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690))).map Grid.toRows)
private def box21110_9_gram15_run32 : Option (Grid 12) := box21110_9_gram15_run32Rows.map Grid.ofRows
private theorem box21110_9_gram15_run32_eq : (box21110_9_gram15_run0.bind (run row21110Orientation.signs 27 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690)) = box21110_9_gram15_run32 := by decide +kernel

private theorem box21110_9_gram15_run : box21110_9_gram14_left.bind (run row21110Orientation.signs 59 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690a490964061409076a354a054654360527621a490a35096406340614054109076a054654363526052654281328271a45154314231762165215321502171203210) = box21110_9_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 27 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690a490964061409076a354a054654360527621a490a35096406340614054109076a054654363526052654281328271a45154314231762165215321502171203210 box21110_9_gram15_run0_eq (box21110_9_gram15_run32_eq)

def box21110_9_gram15 : Tree 12 := .close 59 0x63baa6b8a3b8b3a8a8b6a854a354b3a286717621a690a49096406340614086bab2a69076a854a0548453a2536052853282717621a690a490964061409076a354a054654360527621a490a35096406340614054109076a054654363526052654281328271a45154314231762165215321502171203210
private theorem box21110_9_gram15_checked : box21110_9_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram15_run (by decide +kernel)

private def box21110_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram14_right.bind (run row21110Orientation.signs 32 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453983285328132803282719841a490a350964091409076a0547621a4909640614054109076a265a05460526542a451a05142317621652153215021712042103210))).map Grid.toRows)
private def box21110_9_gram16_run0 : Option (Grid 12) := box21110_9_gram16_run0Rows.map Grid.ofRows
private theorem box21110_9_gram16_run0_eq : (box21110_9_gram14_right.bind (run row21110Orientation.signs 32 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453983285328132803282719841a490a350964091409076a0547621a4909640614054109076a265a05460526542a451a05142317621652153215021712042103210)) = box21110_9_gram16_run0 := by decide +kernel

private def box21110_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram16_run0.bind (run row21110Orientation.signs 32 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453))).map Grid.toRows)
private def box21110_9_gram16_run32 : Option (Grid 12) := box21110_9_gram16_run32Rows.map Grid.ofRows
private theorem box21110_9_gram16_run32_eq : (box21110_9_gram16_run0.bind (run row21110Orientation.signs 32 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453)) = box21110_9_gram16_run32 := by decide +kernel

private def box21110_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram16_run32.bind (run row21110Orientation.signs 11 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b083))).map Grid.toRows)
private def box21110_9_gram16_run64 : Option (Grid 12) := box21110_9_gram16_run64Rows.map Grid.ofRows
private theorem box21110_9_gram16_run64_eq : (box21110_9_gram16_run32.bind (run row21110Orientation.signs 11 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b083)) = box21110_9_gram16_run64 := by decide +kernel

private theorem box21110_9_gram16_run : box21110_9_gram14_right.bind (run row21110Orientation.signs 75 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453983285328132803282719841a490a350964091409076a0547621a4909640614054109076a265a05460526542a451a05142317621652153215021712042103210) = box21110_9_gram16_run64 :=
  run_from_eq row21110Orientation.signs 32 43 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453983285328132803282719841a490a350964091409076a0547621a4909640614054109076a265a05460526542a451a05142317621652153215021712042103210 box21110_9_gram16_run0_eq (run_from_eq row21110Orientation.signs 32 11 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453 box21110_9_gram16_run32_eq (box21110_9_gram16_run64_eq))

def box21110_9_gram16 : Tree 12 := .close 75 0x40a8a8b6a6b0a690a49086baa6b8a8b6a0b6a054b0838453b3a285328271a690a490a840a6409640864086baa8b6b2a69076a854a354a254a05484538532813280328271a690a490a6409640864086979076a0548453983285328132803282719841a490a350964091409076a0547621a4909640614054109076a265a05460526542a451a05142317621652153215021712042103210
private theorem box21110_9_gram16_checked : box21110_9_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box21110_9_gram16_run (by decide +kernel)

def box21110_9_gram14 : Tree 12 := .split 6 0x964090767621964061407120 1 2 (75882818861980) box21110_9_gram15 box21110_9_gram16
private theorem box21110_9_gram14_checked : box21110_9_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram14_run box21110_9_gram14_left_eq box21110_9_gram14_right_eq box21110_9_gram15_checked box21110_9_gram16_checked

def box21110_9_gram12 : Tree 12 := .split 23 0x605290766543a05190417621964063406140a1546052904291325410927392536543732153215021712042103210 0 7 (157701740042488) box21110_9_gram13 box21110_9_gram14
private theorem box21110_9_gram12_checked : box21110_9_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram12_run box21110_9_gram12_left_eq box21110_9_gram12_right_eq box21110_9_gram13_checked box21110_9_gram14_checked

def box21110_9_gram10 : Tree 12 := .split 0 0x0 1 2 (68257064550801) box21110_9_gram11 box21110_9_gram12
private theorem box21110_9_gram10_checked : box21110_9_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram10_run box21110_9_gram10_left_eq box21110_9_gram10_right_eq box21110_9_gram11_checked box21110_9_gram12_checked

def box21110_9_gram6 : Tree 12 := .split 11 0x54102153532150213210215353213210215353213210 0 7 (147745639609418) box21110_9_gram7 box21110_9_gram10
private theorem box21110_9_gram6_checked : box21110_9_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_9_gram6_run box21110_9_gram6_left_eq box21110_9_gram6_right_eq box21110_9_gram7_checked box21110_9_gram10_checked

private def box21110_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram5_right.bind (run row21110Orientation.signs 20 0x92739041823173212130712054103210913250212130321092739253732121307120321021303210))).map Grid.toRows)
private def box21110_9_gram17_run0 : Option (Grid 12) := box21110_9_gram17_run0Rows.map Grid.ofRows
private theorem box21110_9_gram17_run0_eq : (box21110_9_gram5_right.bind (run row21110Orientation.signs 20 0x92739041823173212130712054103210913250212130321092739253732121307120321021303210)) = box21110_9_gram17_run0 := by decide +kernel

private theorem box21110_9_gram17_run : box21110_9_gram5_right.bind (run row21110Orientation.signs 20 0x92739041823173212130712054103210913250212130321092739253732121307120321021303210) = box21110_9_gram17_run0 :=
  box21110_9_gram17_run0_eq

private def box21110_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram17_run0 0 0 0 7 (147745639609418) false).map Grid.toRows)
private def box21110_9_gram17_left : Option (Grid 12) := box21110_9_gram17_leftRows.map Grid.ofRows
private theorem box21110_9_gram17_left_eq : splitChild? row21110Orientation.signs box21110_9_gram17_run0 0 0 0 7 (147745639609418) false = box21110_9_gram17_left := by decide +kernel

private def box21110_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram17_run0 0 0 0 7 (147745639609418) true).map Grid.toRows)
private def box21110_9_gram17_right : Option (Grid 12) := box21110_9_gram17_rightRows.map Grid.ofRows
private theorem box21110_9_gram17_right_eq : splitChild? row21110Orientation.signs box21110_9_gram17_run0 0 0 0 7 (147745639609418) true = box21110_9_gram17_right := by decide +kernel

private def box21110_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram17_left.bind (run row21110Orientation.signs 20 0x70949073904374907390937093407485907385717390934090737453907275328132827173217120))).map Grid.toRows)
private def box21110_9_gram18_run0 : Option (Grid 12) := box21110_9_gram18_run0Rows.map Grid.ofRows
private theorem box21110_9_gram18_run0_eq : (box21110_9_gram17_left.bind (run row21110Orientation.signs 20 0x70949073904374907390937093407485907385717390934090737453907275328132827173217120)) = box21110_9_gram18_run0 := by decide +kernel

private theorem box21110_9_gram18_run : box21110_9_gram17_left.bind (run row21110Orientation.signs 20 0x70949073904374907390937093407485907385717390934090737453907275328132827173217120) = box21110_9_gram18_run0 :=
  box21110_9_gram18_run0_eq

def box21110_9_gram18 : Tree 12 := .close 20 0x70949073904374907390937093407485907385717390934090737453907275328132827173217120
private theorem box21110_9_gram18_checked : box21110_9_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram18_run (by decide +kernel)

private def box21110_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram17_right.bind (run row21110Orientation.signs 6 0x614065436072813282717621))).map Grid.toRows)
private def box21110_9_gram19_run0 : Option (Grid 12) := box21110_9_gram19_run0Rows.map Grid.ofRows
private theorem box21110_9_gram19_run0_eq : (box21110_9_gram17_right.bind (run row21110Orientation.signs 6 0x614065436072813282717621)) = box21110_9_gram19_run0 := by decide +kernel

private theorem box21110_9_gram19_run : box21110_9_gram17_right.bind (run row21110Orientation.signs 6 0x614065436072813282717621) = box21110_9_gram19_run0 :=
  box21110_9_gram19_run0_eq

private def box21110_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram19_run0 0 0 1 2 (93633564994757) false).map Grid.toRows)
private def box21110_9_gram19_left : Option (Grid 12) := box21110_9_gram19_leftRows.map Grid.ofRows
private theorem box21110_9_gram19_left_eq : splitChild? row21110Orientation.signs box21110_9_gram19_run0 0 0 1 2 (93633564994757) false = box21110_9_gram19_left := by decide +kernel

private def box21110_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram19_run0 0 0 1 2 (93633564994757) true).map Grid.toRows)
private def box21110_9_gram19_right : Option (Grid 12) := box21110_9_gram19_rightRows.map Grid.ofRows
private theorem box21110_9_gram19_right_eq : splitChild? row21110Orientation.signs box21110_9_gram19_run0 0 0 1 2 (93633564994757) true = box21110_9_gram19_right := by decide +kernel

private def box21110_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram19_left.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a1549273654393429532813282717621652186409540854063406140541092738453605265429042853275328132803282715431823142316521732153215021712042103210))).map Grid.toRows)
private def box21110_9_gram20_run0 : Option (Grid 12) := box21110_9_gram20_run0Rows.map Grid.ofRows
private theorem box21110_9_gram20_run0_eq : (box21110_9_gram19_left.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a1549273654393429532813282717621652186409540854063406140541092738453605265429042853275328132803282715431823142316521732153215021712042103210)) = box21110_9_gram20_run0 := by decide +kernel

private def box21110_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram20_run0.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a15492736543))).map Grid.toRows)
private def box21110_9_gram20_run32 : Option (Grid 12) := box21110_9_gram20_run32Rows.map Grid.ofRows
private theorem box21110_9_gram20_run32_eq : (box21110_9_gram20_run0.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a15492736543)) = box21110_9_gram20_run32 := by decide +kernel

private def box21110_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram20_run32.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a0548453))).map Grid.toRows)
private def box21110_9_gram20_run64 : Option (Grid 12) := box21110_9_gram20_run64Rows.map Grid.ofRows
private theorem box21110_9_gram20_run64_eq : (box21110_9_gram20_run32.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a0548453)) = box21110_9_gram20_run64 := by decide +kernel

private def box21110_9_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram20_run64.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583))).map Grid.toRows)
private def box21110_9_gram20_run96 : Option (Grid 12) := box21110_9_gram20_run96Rows.map Grid.ofRows
private theorem box21110_9_gram20_run96_eq : (box21110_9_gram20_run64.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583)) = box21110_9_gram20_run96 := by decide +kernel

private def box21110_9_gram20_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram20_run96.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0))).map Grid.toRows)
private def box21110_9_gram20_run128 : Option (Grid 12) := box21110_9_gram20_run128Rows.map Grid.ofRows
private theorem box21110_9_gram20_run128_eq : (box21110_9_gram20_run96.bind (run row21110Orientation.signs 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0)) = box21110_9_gram20_run128 := by decide +kernel

private theorem box21110_9_gram20_run : box21110_9_gram19_left.bind (run row21110Orientation.signs 160 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a1549273654393429532813282717621652186409540854063406140541092738453605265429042853275328132803282715431823142316521732153215021712042103210) = box21110_9_gram20_run128 :=
  run_from_eq row21110Orientation.signs 32 128 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a1549273654393429532813282717621652186409540854063406140541092738453605265429042853275328132803282715431823142316521732153215021712042103210 box21110_9_gram20_run0_eq (run_from_eq row21110Orientation.signs 32 96 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a15492736543 box21110_9_gram20_run32_eq (run_from_eq row21110Orientation.signs 32 64 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a0548453 box21110_9_gram20_run64_eq (run_from_eq row21110Orientation.signs 32 32 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583 box21110_9_gram20_run96_eq (box21110_9_gram20_run128_eq))))

def box21110_9_gram20 : Tree 12 := .close 160 0xb294b26492a39273a253b9a0b4a0a490b460a3b8a8b6a0b6b0a6b396b084a354a054a6b0b9a0b4a0a690a490b460a84086baa6b8a8b6b0a6b084b064a054a6b0a690a490b460a8409640864086baa6b8a8b6b4a57385b084a054b583b3a26052a690a490b460a840a64096408640a3b8b2a6b4a5b084a854a354a254a054b583b08384536543b3a2934290428532867182717621a690a490a640964085406340a354a254a054b283927360528132713280328271a4907385a394b384a05484536543934290428532753281328271a490854063406140b486a275a754a0549273845360529342904285328132803286718271a051a49574857385a1549273654393429532813282717621652186409540854063406140541092738453605265429042853275328132803282715431823142316521732153215021712042103210
private theorem box21110_9_gram20_checked : box21110_9_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box21110_9_gram20_run (by decide +kernel)

private def box21110_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram19_right.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a0514231862165217321532150218640854063408240614021307120541042103210a4957385a1549573927380738453605265429532853275328132827185315431823142316521732153215021213071203210))).map Grid.toRows)
private def box21110_9_gram21_run0 : Option (Grid 12) := box21110_9_gram21_run0Rows.map Grid.ofRows
private theorem box21110_9_gram21_run0_eq : (box21110_9_gram19_right.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a0514231862165217321532150218640854063408240614021307120541042103210a4957385a1549573927380738453605265429532853275328132827185315431823142316521732153215021213071203210)) = box21110_9_gram21_run0 := by decide +kernel

private def box21110_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram21_run0.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a051423186216521732153215021864085406340))).map Grid.toRows)
private def box21110_9_gram21_run32 : Option (Grid 12) := box21110_9_gram21_run32Rows.map Grid.ofRows
private theorem box21110_9_gram21_run32_eq : (box21110_9_gram21_run0.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a051423186216521732153215021864085406340)) = box21110_9_gram21_run32 := by decide +kernel

private def box21110_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram21_run32.bind (run row21110Orientation.signs 18 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321))).map Grid.toRows)
private def box21110_9_gram21_run64 : Option (Grid 12) := box21110_9_gram21_run64Rows.map Grid.ofRows
private theorem box21110_9_gram21_run64_eq : (box21110_9_gram21_run32.bind (run row21110Orientation.signs 18 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321)) = box21110_9_gram21_run64 := by decide +kernel

private theorem box21110_9_gram21_run : box21110_9_gram19_right.bind (run row21110Orientation.signs 82 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a0514231862165217321532150218640854063408240614021307120541042103210a4957385a1549573927380738453605265429532853275328132827185315431823142316521732153215021213071203210) = box21110_9_gram21_run64 :=
  run_from_eq row21110Orientation.signs 32 50 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a0514231862165217321532150218640854063408240614021307120541042103210a4957385a1549573927380738453605265429532853275328132827185315431823142316521732153215021213071203210 box21110_9_gram21_run0_eq (run_from_eq row21110Orientation.signs 32 18 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a051423186216521732153215021864085406340 box21110_9_gram21_run32_eq (box21110_9_gram21_run64_eq))

def box21110_9_gram21 : Tree 12 := .close 82 0x40a9a4b8a8b6a0b6b486b084a854a0549073845393428532867182718031762173215321a690a490964086408540614021307120541042103210b4867385a0549273b063605293429042813271328271a0514231862165217321532150218640854063408240614021307120541042103210a4957385a1549573927380738453605265429532853275328132827185315431823142316521732153215021213071203210
private theorem box21110_9_gram21_checked : box21110_9_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box21110_9_gram21_run (by decide +kernel)

def box21110_9_gram19 : Tree 12 := .split 6 0x614065436072813282717621 1 2 (93633564994757) box21110_9_gram20 box21110_9_gram21
private theorem box21110_9_gram19_checked : box21110_9_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram19_run box21110_9_gram19_left_eq box21110_9_gram19_right_eq box21110_9_gram20_checked box21110_9_gram21_checked

def box21110_9_gram17 : Tree 12 := .split 20 0x92739041823173212130712054103210913250212130321092739253732121307120321021303210 0 7 (147745639609418) box21110_9_gram18 box21110_9_gram19
private theorem box21110_9_gram17_checked : box21110_9_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_9_gram17_run box21110_9_gram17_left_eq box21110_9_gram17_right_eq box21110_9_gram18_checked box21110_9_gram19_checked

def box21110_9_gram5 : Tree 12 := .split 0 0x0 1 2 (83508573173160) box21110_9_gram6 box21110_9_gram17
theorem box21110_9_gram5_checked : box21110_9_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_9_gram5_run box21110_9_gram5_left_eq box21110_9_gram5_right_eq box21110_9_gram6_checked box21110_9_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

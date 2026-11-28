module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram140_right.bind (run row5620Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5620_15_gram170_run0 : Option (Grid 12) := box5620_15_gram170_run0Rows.map Grid.ofRows
private theorem box5620_15_gram170_run0_eq : (box5620_15_gram140_right.bind (run row5620Orientation.signs 1 0x9073)) = box5620_15_gram170_run0 := by decide +kernel

private theorem box5620_15_gram170_run : box5620_15_gram140_right.bind (run row5620Orientation.signs 1 0x9073) = box5620_15_gram170_run0 :=
  box5620_15_gram170_run0_eq

private def box5620_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram170_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram170_left : Option (Grid 12) := box5620_15_gram170_leftRows.map Grid.ofRows
private theorem box5620_15_gram170_left_eq : splitChild? row5620Orientation.signs box5620_15_gram170_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram170_left := by decide +kernel

private def box5620_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram170_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram170_right : Option (Grid 12) := box5620_15_gram170_rightRows.map Grid.ofRows
private theorem box5620_15_gram170_right_eq : splitChild? row5620Orientation.signs box5620_15_gram170_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram170_right := by decide +kernel

private def box5620_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram170_left.bind (run row5620Orientation.signs 8 0xa0638031a697a3978396769390739063984381434391))).map Grid.toRows)
private def box5620_15_gram171_run0 : Option (Grid 12) := box5620_15_gram171_run0Rows.map Grid.ofRows
private theorem box5620_15_gram171_run0_eq : (box5620_15_gram170_left.bind (run row5620Orientation.signs 8 0xa0638031a697a3978396769390739063984381434391)) = box5620_15_gram171_run0 := by decide +kernel

private def box5620_15_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram171_run0.bind (run row5620Orientation.signs 3 0xa0638031a697))).map Grid.toRows)
private def box5620_15_gram171_run8 : Option (Grid 12) := box5620_15_gram171_run8Rows.map Grid.ofRows
private theorem box5620_15_gram171_run8_eq : (box5620_15_gram171_run0.bind (run row5620Orientation.signs 3 0xa0638031a697)) = box5620_15_gram171_run8 := by decide +kernel

private theorem box5620_15_gram171_run : box5620_15_gram170_left.bind (run row5620Orientation.signs 11 0xa0638031a697a3978396769390739063984381434391) = box5620_15_gram171_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa0638031a697a3978396769390739063984381434391 box5620_15_gram171_run0_eq (box5620_15_gram171_run8_eq)

private def box5620_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram171_run8 0 0 1 9 (45618224386647) false).map Grid.toRows)
private def box5620_15_gram171_left : Option (Grid 12) := box5620_15_gram171_leftRows.map Grid.ofRows
private theorem box5620_15_gram171_left_eq : splitChild? row5620Orientation.signs box5620_15_gram171_run8 0 0 1 9 (45618224386647) false = box5620_15_gram171_left := by decide +kernel

private def box5620_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram171_run8 0 0 1 9 (45618224386647) true).map Grid.toRows)
private def box5620_15_gram171_right : Option (Grid 12) := box5620_15_gram171_rightRows.map Grid.ofRows
private theorem box5620_15_gram171_right_eq : splitChild? row5620Orientation.signs box5620_15_gram171_run8 0 0 1 9 (45618224386647) true = box5620_15_gram171_right := by decide +kernel

private def box5620_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram171_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29192612190a173926121907196))).map Grid.toRows)
private def box5620_15_gram172_run0 : Option (Grid 12) := box5620_15_gram172_run0Rows.map Grid.ofRows
private theorem box5620_15_gram172_run0_eq : (box5620_15_gram171_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29192612190a173926121907196)) = box5620_15_gram172_run0 := by decide +kernel

private def box5620_15_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram172_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5620_15_gram172_run8 : Option (Grid 12) := box5620_15_gram172_run8Rows.map Grid.ofRows
private theorem box5620_15_gram172_run8_eq : (box5620_15_gram172_run0.bind (run row5620Orientation.signs 3 0xa29595a2a295)) = box5620_15_gram172_run8 := by decide +kernel

private theorem box5620_15_gram172_run : box5620_15_gram171_left.bind (run row5620Orientation.signs 11 0xa29595a2a29595a2a29192612190a173926121907196) = box5620_15_gram172_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a29595a2a29192612190a173926121907196 box5620_15_gram172_run0_eq (box5620_15_gram172_run8_eq)

private def box5620_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram172_run8 0 0 7 9 (-86070898733552) false).map Grid.toRows)
private def box5620_15_gram172_left : Option (Grid 12) := box5620_15_gram172_leftRows.map Grid.ofRows
private theorem box5620_15_gram172_left_eq : splitChild? row5620Orientation.signs box5620_15_gram172_run8 0 0 7 9 (-86070898733552) false = box5620_15_gram172_left := by decide +kernel

private def box5620_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram172_run8 0 0 7 9 (-86070898733552) true).map Grid.toRows)
private def box5620_15_gram172_right : Option (Grid 12) := box5620_15_gram172_rightRows.map Grid.ofRows
private theorem box5620_15_gram172_right_eq : splitChild? row5620Orientation.signs box5620_15_gram172_run8 0 0 7 9 (-86070898733552) true = box5620_15_gram172_right := by decide +kernel

private def box5620_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram172_left.bind (run row5620Orientation.signs 8 0x95a2506265a77590a29595a2a29595a2a291a295a17395a25062a29165a7a697a397a19760977693))).map Grid.toRows)
private def box5620_15_gram173_run0 : Option (Grid 12) := box5620_15_gram173_run0Rows.map Grid.ofRows
private theorem box5620_15_gram173_run0_eq : (box5620_15_gram172_left.bind (run row5620Orientation.signs 8 0x95a2506265a77590a29595a2a29595a2a291a295a17395a25062a29165a7a697a397a19760977693)) = box5620_15_gram173_run0 := by decide +kernel

private def box5620_15_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram173_run0.bind (run row5620Orientation.signs 8 0x95a2506265a77590a29595a2a29595a2a291a295a17395a2))).map Grid.toRows)
private def box5620_15_gram173_run8 : Option (Grid 12) := box5620_15_gram173_run8Rows.map Grid.ofRows
private theorem box5620_15_gram173_run8_eq : (box5620_15_gram173_run0.bind (run row5620Orientation.signs 8 0x95a2506265a77590a29595a2a29595a2a291a295a17395a2)) = box5620_15_gram173_run8 := by decide +kernel

private def box5620_15_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram173_run8.bind (run row5620Orientation.signs 4 0x95a2506265a77590))).map Grid.toRows)
private def box5620_15_gram173_run16 : Option (Grid 12) := box5620_15_gram173_run16Rows.map Grid.ofRows
private theorem box5620_15_gram173_run16_eq : (box5620_15_gram173_run8.bind (run row5620Orientation.signs 4 0x95a2506265a77590)) = box5620_15_gram173_run16 := by decide +kernel

private theorem box5620_15_gram173_run : box5620_15_gram172_left.bind (run row5620Orientation.signs 20 0x95a2506265a77590a29595a2a29595a2a291a295a17395a25062a29165a7a697a397a19760977693) = box5620_15_gram173_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x95a2506265a77590a29595a2a29595a2a291a295a17395a25062a29165a7a697a397a19760977693 box5620_15_gram173_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x95a2506265a77590a29595a2a29595a2a291a295a17395a2 box5620_15_gram173_run8_eq (box5620_15_gram173_run16_eq))

private def box5620_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram173_run16 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram173_left : Option (Grid 12) := box5620_15_gram173_leftRows.map Grid.ofRows
private theorem box5620_15_gram173_left_eq : splitChild? row5620Orientation.signs box5620_15_gram173_run16 0 0 3 9 (-160164063964344) false = box5620_15_gram173_left := by decide +kernel

private def box5620_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram173_run16 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram173_right : Option (Grid 12) := box5620_15_gram173_rightRows.map Grid.ofRows
private theorem box5620_15_gram173_right_eq : splitChild? row5620Orientation.signs box5620_15_gram173_run16 0 0 3 9 (-160164063964344) true = box5620_15_gram173_right := by decide +kernel

private def box5620_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram173_left.bind (run row5620Orientation.signs 8 0x72a5a2957590a29772a550a2a291926195a0759072902190a0976193709390739063))).map Grid.toRows)
private def box5620_15_gram174_run0 : Option (Grid 12) := box5620_15_gram174_run0Rows.map Grid.ofRows
private theorem box5620_15_gram174_run0_eq : (box5620_15_gram173_left.bind (run row5620Orientation.signs 8 0x72a5a2957590a29772a550a2a291926195a0759072902190a0976193709390739063)) = box5620_15_gram174_run0 := by decide +kernel

private def box5620_15_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram174_run0.bind (run row5620Orientation.signs 8 0x72a5a2957590a29772a550a2a291926195a0))).map Grid.toRows)
private def box5620_15_gram174_run8 : Option (Grid 12) := box5620_15_gram174_run8Rows.map Grid.ofRows
private theorem box5620_15_gram174_run8_eq : (box5620_15_gram174_run0.bind (run row5620Orientation.signs 8 0x72a5a2957590a29772a550a2a291926195a0)) = box5620_15_gram174_run8 := by decide +kernel

private def box5620_15_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram174_run8.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_15_gram174_run16 : Option (Grid 12) := box5620_15_gram174_run16Rows.map Grid.ofRows
private theorem box5620_15_gram174_run16_eq : (box5620_15_gram174_run8.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_15_gram174_run16 := by decide +kernel

private theorem box5620_15_gram174_run : box5620_15_gram173_left.bind (run row5620Orientation.signs 17 0x72a5a2957590a29772a550a2a291926195a0759072902190a0976193709390739063) = box5620_15_gram174_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x72a5a2957590a29772a550a2a291926195a0759072902190a0976193709390739063 box5620_15_gram174_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a2957590a29772a550a2a291926195a0 box5620_15_gram174_run8_eq (box5620_15_gram174_run16_eq))

def box5620_15_gram174 : Tree 12 := .close 17 0x72a5a2957590a29772a550a2a291926195a0759072902190a0976193709390739063
private theorem box5620_15_gram174_checked : box5620_15_gram174.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram174_run (by decide +kernel)

private def box5620_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram173_right.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a291926175907290219065a7a697a397a0977693709390637590))).map Grid.toRows)
private def box5620_15_gram175_run0 : Option (Grid 12) := box5620_15_gram175_run0Rows.map Grid.ofRows
private theorem box5620_15_gram175_run0_eq : (box5620_15_gram173_right.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a291926175907290219065a7a697a397a0977693709390637590)) = box5620_15_gram175_run0 := by decide +kernel

private def box5620_15_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram175_run0.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a2919261759072902190))).map Grid.toRows)
private def box5620_15_gram175_run8 : Option (Grid 12) := box5620_15_gram175_run8Rows.map Grid.ofRows
private theorem box5620_15_gram175_run8_eq : (box5620_15_gram175_run0.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a2919261759072902190)) = box5620_15_gram175_run8 := by decide +kernel

private def box5620_15_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram175_run8.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163))).map Grid.toRows)
private def box5620_15_gram175_run16 : Option (Grid 12) := box5620_15_gram175_run16Rows.map Grid.ofRows
private theorem box5620_15_gram175_run16_eq : (box5620_15_gram175_run8.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163)) = box5620_15_gram175_run16 := by decide +kernel

private def box5620_15_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram175_run16.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130))).map Grid.toRows)
private def box5620_15_gram175_run24 : Option (Grid 12) := box5620_15_gram175_run24Rows.map Grid.ofRows
private theorem box5620_15_gram175_run24_eq : (box5620_15_gram175_run16.bind (run row5620Orientation.signs 8 0x976272909270927672a5a29570939063607295a1a291926151a075902130)) = box5620_15_gram175_run24 := by decide +kernel

private def box5620_15_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram175_run24.bind (run row5620Orientation.signs 7 0x976272909270927672a5a2957093))).map Grid.toRows)
private def box5620_15_gram175_run32 : Option (Grid 12) := box5620_15_gram175_run32Rows.map Grid.ofRows
private theorem box5620_15_gram175_run32_eq : (box5620_15_gram175_run24.bind (run row5620Orientation.signs 7 0x976272909270927672a5a2957093)) = box5620_15_gram175_run32 := by decide +kernel

private theorem box5620_15_gram175_run : box5620_15_gram173_right.bind (run row5620Orientation.signs 39 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a291926175907290219065a7a697a397a0977693709390637590) = box5620_15_gram175_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a291926175907290219065a7a697a397a0977693709390637590 box5620_15_gram175_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a2919261759072902190 box5620_15_gram175_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163 box5620_15_gram175_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x976272909270927672a5a29570939063607295a1a291926151a075902130 box5620_15_gram175_run24_eq (box5620_15_gram175_run32_eq))))

def box5620_15_gram175 : Tree 12 := .close 39 0x976272909270927672a5a29570939063607295a1a291926151a075902130321051a932a7a29772a5a295a1737163a06395a25062a291926175907290219065a7a697a397a0977693709390637590
private theorem box5620_15_gram175_checked : box5620_15_gram175.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram175_run (by decide +kernel)

def box5620_15_gram173 : Tree 12 := .split 20 0x95a2506265a77590a29595a2a29595a2a291a295a17395a25062a29165a7a697a397a19760977693 3 9 (-160164063964344) box5620_15_gram174 box5620_15_gram175
private theorem box5620_15_gram173_checked : box5620_15_gram173.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram172_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram173_run box5620_15_gram173_left_eq box5620_15_gram173_right_eq box5620_15_gram174_checked box5620_15_gram175_checked

private def box5620_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram172_right.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073))).map Grid.toRows)
private def box5620_15_gram176_run0 : Option (Grid 12) := box5620_15_gram176_run0Rows.map Grid.ofRows
private theorem box5620_15_gram176_run0_eq : (box5620_15_gram172_right.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073)) = box5620_15_gram176_run0 := by decide +kernel

private def box5620_15_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram176_run0.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397))).map Grid.toRows)
private def box5620_15_gram176_run8 : Option (Grid 12) := box5620_15_gram176_run8Rows.map Grid.ofRows
private theorem box5620_15_gram176_run8_eq : (box5620_15_gram176_run0.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397)) = box5620_15_gram176_run8 := by decide +kernel

private def box5620_15_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram176_run8.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a063))).map Grid.toRows)
private def box5620_15_gram176_run16 : Option (Grid 12) := box5620_15_gram176_run16Rows.map Grid.ofRows
private theorem box5620_15_gram176_run16_eq : (box5620_15_gram176_run8.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a063)) = box5620_15_gram176_run16 := by decide +kernel

private def box5620_15_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram176_run16.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a2))).map Grid.toRows)
private def box5620_15_gram176_run24 : Option (Grid 12) := box5620_15_gram176_run24Rows.map Grid.ofRows
private theorem box5620_15_gram176_run24_eq : (box5620_15_gram176_run16.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a2)) = box5620_15_gram176_run24 := by decide +kernel

private def box5620_15_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram176_run24.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a270929072926175902190))).map Grid.toRows)
private def box5620_15_gram176_run32 : Option (Grid 12) := box5620_15_gram176_run32Rows.map Grid.ofRows
private theorem box5620_15_gram176_run32_eq : (box5620_15_gram176_run24.bind (run row5620Orientation.signs 8 0x93629270327072a5a29595a270929072926175902190)) = box5620_15_gram176_run32 := by decide +kernel

private def box5620_15_gram176_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram176_run32.bind (run row5620Orientation.signs 3 0x936292703270))).map Grid.toRows)
private def box5620_15_gram176_run40 : Option (Grid 12) := box5620_15_gram176_run40Rows.map Grid.ofRows
private theorem box5620_15_gram176_run40_eq : (box5620_15_gram176_run32.bind (run row5620Orientation.signs 3 0x936292703270)) = box5620_15_gram176_run40 := by decide +kernel

private theorem box5620_15_gram176_run : box5620_15_gram172_right.bind (run row5620Orientation.signs 43 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073) = box5620_15_gram176_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073 box5620_15_gram176_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397 box5620_15_gram176_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a063 box5620_15_gram176_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a2 box5620_15_gram176_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x93629270327072a5a29595a270929072926175902190 box5620_15_gram176_run32_eq (box5620_15_gram176_run40_eq)))))

def box5620_15_gram176 : Tree 12 := .close 43 0x93629270327072a5a29595a2709290729261759021909270321032a7a29772a5a29595a250a27590a29772a5a29595a075907290a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073
private theorem box5620_15_gram176_checked : box5620_15_gram176.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram176_run (by decide +kernel)

def box5620_15_gram172 : Tree 12 := .split 11 0xa29595a2a29595a2a29192612190a173926121907196 7 9 (-86070898733552) box5620_15_gram173 box5620_15_gram176
private theorem box5620_15_gram172_checked : box5620_15_gram172.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram172_run box5620_15_gram172_left_eq box5620_15_gram172_right_eq box5620_15_gram173_checked box5620_15_gram176_checked

private def box5620_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram171_right.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b3878796839692868194806282919841813032108062829142902190819480434391429140919031))).map Grid.toRows)
private def box5620_15_gram177_run0 : Option (Grid 12) := box5620_15_gram177_run0Rows.map Grid.ofRows
private theorem box5620_15_gram177_run0_eq : (box5620_15_gram171_right.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b3878796839692868194806282919841813032108062829142902190819480434391429140919031)) = box5620_15_gram177_run0 := by decide +kernel

private def box5620_15_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run0.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b38787968396928681948062829198418130321080628291))).map Grid.toRows)
private def box5620_15_gram177_run8 : Option (Grid 12) := box5620_15_gram177_run8Rows.map Grid.ofRows
private theorem box5620_15_gram177_run8_eq : (box5620_15_gram177_run0.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b38787968396928681948062829198418130321080628291)) = box5620_15_gram177_run8 := by decide +kernel

private def box5620_15_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run8.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b387879683969286))).map Grid.toRows)
private def box5620_15_gram177_run16 : Option (Grid 12) := box5620_15_gram177_run16Rows.map Grid.ofRows
private theorem box5620_15_gram177_run16_eq : (box5620_15_gram177_run8.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b387879683969286)) = box5620_15_gram177_run16 := by decide +kernel

private def box5620_15_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run16.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b973))).map Grid.toRows)
private def box5620_15_gram177_run24 : Option (Grid 12) := box5620_15_gram177_run24Rows.map Grid.ofRows
private theorem box5620_15_gram177_run24_eq : (box5620_15_gram177_run16.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b973)) = box5620_15_gram177_run24 := by decide +kernel

private def box5620_15_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run24.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796))).map Grid.toRows)
private def box5620_15_gram177_run32 : Option (Grid 12) := box5620_15_gram177_run32Rows.map Grid.ofRows
private theorem box5620_15_gram177_run32_eq : (box5620_15_gram177_run24.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796)) = box5620_15_gram177_run32 := by decide +kernel

private def box5620_15_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run32.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043))).map Grid.toRows)
private def box5620_15_gram177_run40 : Option (Grid 12) := box5620_15_gram177_run40Rows.map Grid.ofRows
private theorem box5620_15_gram177_run40_eq : (box5620_15_gram177_run32.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043)) = box5620_15_gram177_run40 := by decide +kernel

private def box5620_15_gram177_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run40.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b9819841904181308396928682948194))).map Grid.toRows)
private def box5620_15_gram177_run48 : Option (Grid 12) := box5620_15_gram177_run48Rows.map Grid.ofRows
private theorem box5620_15_gram177_run48_eq : (box5620_15_gram177_run40.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b0928062b9819841904181308396928682948194)) = box5620_15_gram177_run48 := by decide +kernel

private def box5620_15_gram177_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram177_run48.bind (run row5620Orientation.signs 6 0x80b7b0978796b043b0928062))).map Grid.toRows)
private def box5620_15_gram177_run56 : Option (Grid 12) := box5620_15_gram177_run56Rows.map Grid.ofRows
private theorem box5620_15_gram177_run56_eq : (box5620_15_gram177_run48.bind (run row5620Orientation.signs 6 0x80b7b0978796b043b0928062)) = box5620_15_gram177_run56 := by decide +kernel

private theorem box5620_15_gram177_run : box5620_15_gram171_right.bind (run row5620Orientation.signs 62 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b3878796839692868194806282919841813032108062829142902190819480434391429140919031) = box5620_15_gram177_run56 :=
  run_from_eq row5620Orientation.signs 8 54 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b3878796839692868194806282919841813032108062829142902190819480434391429140919031 box5620_15_gram177_run0_eq (run_from_eq row5620Orientation.signs 8 46 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b38787968396928681948062829198418130321080628291 box5620_15_gram177_run8_eq (run_from_eq row5620Orientation.signs 8 38 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b387879683969286 box5620_15_gram177_run16_eq (run_from_eq row5620Orientation.signs 8 30 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b973 box5620_15_gram177_run24_eq (run_from_eq row5620Orientation.signs 8 22 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796 box5620_15_gram177_run32_eq (run_from_eq row5620Orientation.signs 8 14 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043 box5620_15_gram177_run40_eq (run_from_eq row5620Orientation.signs 8 6 0x80b7b0978796b043b0928062b9819841904181308396928682948194 box5620_15_gram177_run48_eq (box5620_15_gram177_run56_eq)))))))

def box5620_15_gram177 : Tree 12 := .close 62 0x80b7b0978796b043b0928062b98198419041813083969286829481944283b183b0834083b973b24382438043b19280624291826132619841b3878796839692868194b984b4834283b183b9738291984121908130b3878796839692868194806282919841813032108062829142902190819480434391429140919031
private theorem box5620_15_gram177_checked : box5620_15_gram177.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram171_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram177_run (by decide +kernel)

def box5620_15_gram171 : Tree 12 := .split 11 0xa0638031a697a3978396769390739063984381434391 1 9 (45618224386647) box5620_15_gram172 box5620_15_gram177
private theorem box5620_15_gram171_checked : box5620_15_gram171.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram170_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram171_run box5620_15_gram171_left_eq box5620_15_gram171_right_eq box5620_15_gram172_checked box5620_15_gram177_checked

private def box5620_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram170_right.bind (run row5620Orientation.signs 7 0x3210213032104290213032969063))).map Grid.toRows)
private def box5620_15_gram178_run0 : Option (Grid 12) := box5620_15_gram178_run0Rows.map Grid.ofRows
private theorem box5620_15_gram178_run0_eq : (box5620_15_gram170_right.bind (run row5620Orientation.signs 7 0x3210213032104290213032969063)) = box5620_15_gram178_run0 := by decide +kernel

private theorem box5620_15_gram178_run : box5620_15_gram170_right.bind (run row5620Orientation.signs 7 0x3210213032104290213032969063) = box5620_15_gram178_run0 :=
  box5620_15_gram178_run0_eq

private def box5620_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram178_run0 0 0 1 9 (45618224386647) false).map Grid.toRows)
private def box5620_15_gram178_left : Option (Grid 12) := box5620_15_gram178_leftRows.map Grid.ofRows
private theorem box5620_15_gram178_left_eq : splitChild? row5620Orientation.signs box5620_15_gram178_run0 0 0 1 9 (45618224386647) false = box5620_15_gram178_left := by decide +kernel

private def box5620_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram178_run0 0 0 1 9 (45618224386647) true).map Grid.toRows)
private def box5620_15_gram178_right : Option (Grid 12) := box5620_15_gram178_rightRows.map Grid.ofRows
private theorem box5620_15_gram178_right_eq : splitChild? row5620Orientation.signs box5620_15_gram178_run0 0 0 1 9 (45618224386647) true = box5620_15_gram178_right := by decide +kernel

private def box5620_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram178_left.bind (run row5620Orientation.signs 8 0x50626032926121303296659292612130321032969261213032103296926121303210329692612130329671969261))).map Grid.toRows)
private def box5620_15_gram179_run0 : Option (Grid 12) := box5620_15_gram179_run0Rows.map Grid.ofRows
private theorem box5620_15_gram179_run0_eq : (box5620_15_gram178_left.bind (run row5620Orientation.signs 8 0x50626032926121303296659292612130321032969261213032103296926121303210329692612130329671969261)) = box5620_15_gram179_run0 := by decide +kernel

private def box5620_15_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram179_run0.bind (run row5620Orientation.signs 8 0x506260329261213032966592926121303210329692612130321032969261))).map Grid.toRows)
private def box5620_15_gram179_run8 : Option (Grid 12) := box5620_15_gram179_run8Rows.map Grid.ofRows
private theorem box5620_15_gram179_run8_eq : (box5620_15_gram179_run0.bind (run row5620Orientation.signs 8 0x506260329261213032966592926121303210329692612130321032969261)) = box5620_15_gram179_run8 := by decide +kernel

private def box5620_15_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram179_run8.bind (run row5620Orientation.signs 7 0x5062603292612130329665929261))).map Grid.toRows)
private def box5620_15_gram179_run16 : Option (Grid 12) := box5620_15_gram179_run16Rows.map Grid.ofRows
private theorem box5620_15_gram179_run16_eq : (box5620_15_gram179_run8.bind (run row5620Orientation.signs 7 0x5062603292612130329665929261)) = box5620_15_gram179_run16 := by decide +kernel

private theorem box5620_15_gram179_run : box5620_15_gram178_left.bind (run row5620Orientation.signs 23 0x50626032926121303296659292612130321032969261213032103296926121303210329692612130329671969261) = box5620_15_gram179_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x50626032926121303296659292612130321032969261213032103296926121303210329692612130329671969261 box5620_15_gram179_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x506260329261213032966592926121303210329692612130321032969261 box5620_15_gram179_run8_eq (box5620_15_gram179_run16_eq))

private def box5620_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram179_run16 0 0 7 9 (-86070898733552) false).map Grid.toRows)
private def box5620_15_gram179_left : Option (Grid 12) := box5620_15_gram179_leftRows.map Grid.ofRows
private theorem box5620_15_gram179_left_eq : splitChild? row5620Orientation.signs box5620_15_gram179_run16 0 0 7 9 (-86070898733552) false = box5620_15_gram179_left := by decide +kernel

private def box5620_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram179_run16 0 0 7 9 (-86070898733552) true).map Grid.toRows)
private def box5620_15_gram179_right : Option (Grid 12) := box5620_15_gram179_rightRows.map Grid.ofRows
private theorem box5620_15_gram179_right_eq : splitChild? row5620Orientation.signs box5620_15_gram179_run16 0 0 7 9 (-86070898733552) true = box5620_15_gram179_right := by decide +kernel

private def box5620_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram179_left.bind (run row5620Orientation.signs 8 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2a291a295a173a06395a2a39721303210))).map Grid.toRows)
private def box5620_15_gram180_run0 : Option (Grid 12) := box5620_15_gram180_run0Rows.map Grid.ofRows
private theorem box5620_15_gram180_run0_eq : (box5620_15_gram179_left.bind (run row5620Orientation.signs 8 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2a291a295a173a06395a2a39721303210)) = box5620_15_gram180_run0 := by decide +kernel

private def box5620_15_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram180_run0.bind (run row5620Orientation.signs 8 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2))).map Grid.toRows)
private def box5620_15_gram180_run8 : Option (Grid 12) := box5620_15_gram180_run8Rows.map Grid.ofRows
private theorem box5620_15_gram180_run8_eq : (box5620_15_gram180_run0.bind (run row5620Orientation.signs 8 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2)) = box5620_15_gram180_run8 := by decide +kernel

private def box5620_15_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram180_run8.bind (run row5620Orientation.signs 7 0xa29595a2759072a5a29595a2a295))).map Grid.toRows)
private def box5620_15_gram180_run16 : Option (Grid 12) := box5620_15_gram180_run16Rows.map Grid.ofRows
private theorem box5620_15_gram180_run16_eq : (box5620_15_gram180_run8.bind (run row5620Orientation.signs 7 0xa29595a2759072a5a29595a2a295)) = box5620_15_gram180_run16 := by decide +kernel

private theorem box5620_15_gram180_run : box5620_15_gram179_left.bind (run row5620Orientation.signs 23 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2a291a295a173a06395a2a39721303210) = box5620_15_gram180_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2a291a295a173a06395a2a39721303210 box5620_15_gram180_run0_eq (run_from_eq row5620Orientation.signs 8 7 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2 box5620_15_gram180_run8_eq (box5620_15_gram180_run16_eq))

private def box5620_15_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram180_run16 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram180_left : Option (Grid 12) := box5620_15_gram180_leftRows.map Grid.ofRows
private theorem box5620_15_gram180_left_eq : splitChild? row5620Orientation.signs box5620_15_gram180_run16 0 0 3 9 (-140350146490306) false = box5620_15_gram180_left := by decide +kernel

private def box5620_15_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram180_run16 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram180_right : Option (Grid 12) := box5620_15_gram180_rightRows.map Grid.ofRows
private theorem box5620_15_gram180_right_eq : splitChild? row5620Orientation.signs box5620_15_gram180_run16 0 0 3 9 (-140350146490306) true = box5620_15_gram180_right := by decide +kernel

private def box5620_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram180_left.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590219065a7a697a3977693609390739031))).map Grid.toRows)
private def box5620_15_gram181_run0 : Option (Grid 12) := box5620_15_gram181_run0Rows.map Grid.ofRows
private theorem box5620_15_gram181_run0_eq : (box5620_15_gram180_left.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590219065a7a697a3977693609390739031)) = box5620_15_gram181_run0 := by decide +kernel

private def box5620_15_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram181_run0.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590))).map Grid.toRows)
private def box5620_15_gram181_run8 : Option (Grid 12) := box5620_15_gram181_run8Rows.map Grid.ofRows
private theorem box5620_15_gram181_run8_eq : (box5620_15_gram181_run0.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590)) = box5620_15_gram181_run8 := by decide +kernel

private def box5620_15_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram181_run8.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5))).map Grid.toRows)
private def box5620_15_gram181_run16 : Option (Grid 12) := box5620_15_gram181_run16Rows.map Grid.ofRows
private theorem box5620_15_gram181_run16_eq : (box5620_15_gram181_run8.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5)) = box5620_15_gram181_run16 := by decide +kernel

private def box5620_15_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram181_run16.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a2))).map Grid.toRows)
private def box5620_15_gram181_run24 : Option (Grid 12) := box5620_15_gram181_run24Rows.map Grid.ofRows
private theorem box5620_15_gram181_run24_eq : (box5620_15_gram181_run16.bind (run row5620Orientation.signs 8 0x703232103297927672a5a29572937093906395a2)) = box5620_15_gram181_run24 := by decide +kernel

private def box5620_15_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram181_run24.bind (run row5620Orientation.signs 2 0x70323210))).map Grid.toRows)
private def box5620_15_gram181_run32 : Option (Grid 12) := box5620_15_gram181_run32Rows.map Grid.ofRows
private theorem box5620_15_gram181_run32_eq : (box5620_15_gram181_run24.bind (run row5620Orientation.signs 2 0x70323210)) = box5620_15_gram181_run32 := by decide +kernel

private theorem box5620_15_gram181_run : box5620_15_gram180_left.bind (run row5620Orientation.signs 34 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590219065a7a697a3977693609390739031) = box5620_15_gram181_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590219065a7a697a3977693609390739031 box5620_15_gram181_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590 box5620_15_gram181_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5 box5620_15_gram181_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x703232103297927672a5a29572937093906395a2 box5620_15_gram181_run24_eq (box5620_15_gram181_run32_eq))))

def box5620_15_gram181 : Tree 12 := .close 34 0x703232103297927672a5a29572937093906395a26072a2917590213032103297927672a5a2957293a17395a25062a29192617590219065a7a697a3977693609390739031
private theorem box5620_15_gram181_checked : box5620_15_gram181.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram180_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram181_run (by decide +kernel)

private def box5620_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram180_right.bind (run row5620Orientation.signs 8 0xa2515190213051203210a297a1975097329672a5a295729371932193917395a250a27192a291a091973192319031))).map Grid.toRows)
private def box5620_15_gram182_run0 : Option (Grid 12) := box5620_15_gram182_run0Rows.map Grid.ofRows
private theorem box5620_15_gram182_run0_eq : (box5620_15_gram180_right.bind (run row5620Orientation.signs 8 0xa2515190213051203210a297a1975097329672a5a295729371932193917395a250a27192a291a091973192319031)) = box5620_15_gram182_run0 := by decide +kernel

private def box5620_15_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram182_run0.bind (run row5620Orientation.signs 8 0xa2515190213051203210a297a1975097329672a5a2957293719321939173))).map Grid.toRows)
private def box5620_15_gram182_run8 : Option (Grid 12) := box5620_15_gram182_run8Rows.map Grid.ofRows
private theorem box5620_15_gram182_run8_eq : (box5620_15_gram182_run0.bind (run row5620Orientation.signs 8 0xa2515190213051203210a297a1975097329672a5a2957293719321939173)) = box5620_15_gram182_run8 := by decide +kernel

private def box5620_15_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram182_run8.bind (run row5620Orientation.signs 7 0xa2515190213051203210a297a197))).map Grid.toRows)
private def box5620_15_gram182_run16 : Option (Grid 12) := box5620_15_gram182_run16Rows.map Grid.ofRows
private theorem box5620_15_gram182_run16_eq : (box5620_15_gram182_run8.bind (run row5620Orientation.signs 7 0xa2515190213051203210a297a197)) = box5620_15_gram182_run16 := by decide +kernel

private theorem box5620_15_gram182_run : box5620_15_gram180_right.bind (run row5620Orientation.signs 23 0xa2515190213051203210a297a1975097329672a5a295729371932193917395a250a27192a291a091973192319031) = box5620_15_gram182_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0xa2515190213051203210a297a1975097329672a5a295729371932193917395a250a27192a291a091973192319031 box5620_15_gram182_run0_eq (run_from_eq row5620Orientation.signs 8 7 0xa2515190213051203210a297a1975097329672a5a2957293719321939173 box5620_15_gram182_run8_eq (box5620_15_gram182_run16_eq))

def box5620_15_gram182 : Tree 12 := .close 23 0xa2515190213051203210a297a1975097329672a5a295729371932193917395a250a27192a291a091973192319031
private theorem box5620_15_gram182_checked : box5620_15_gram182.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram180_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram182_run (by decide +kernel)

def box5620_15_gram180 : Tree 12 := .split 23 0xa29595a2759072a5a29595a2a29595a2a29595a27590a29595a2a29595a2a291a295a173a06395a2a39721303210 3 9 (-140350146490306) box5620_15_gram181 box5620_15_gram182
private theorem box5620_15_gram180_checked : box5620_15_gram180.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram179_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram180_run box5620_15_gram180_left_eq box5620_15_gram180_right_eq box5620_15_gram181_checked box5620_15_gram182_checked

private def box5620_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram179_right.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397))).map Grid.toRows)
private def box5620_15_gram183_run0 : Option (Grid 12) := box5620_15_gram183_run0Rows.map Grid.ofRows
private theorem box5620_15_gram183_run0_eq : (box5620_15_gram179_right.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397)) = box5620_15_gram183_run0 := by decide +kernel

private theorem box5620_15_gram183_run : box5620_15_gram179_right.bind (run row5620Orientation.signs 6 0x95a2a29595a2a291a173a397) = box5620_15_gram183_run0 :=
  box5620_15_gram183_run0_eq

private def box5620_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram183_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram183_left : Option (Grid 12) := box5620_15_gram183_leftRows.map Grid.ofRows
private theorem box5620_15_gram183_left_eq : splitChild? row5620Orientation.signs box5620_15_gram183_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram183_left := by decide +kernel

private def box5620_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram183_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram183_right : Option (Grid 12) := box5620_15_gram183_rightRows.map Grid.ofRows
private theorem box5620_15_gram183_right_eq : splitChild? row5620Orientation.signs box5620_15_gram183_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram183_right := by decide +kernel

private def box5620_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram183_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290219065a7a697a3977693609390739031))).map Grid.toRows)
private def box5620_15_gram184_run0 : Option (Grid 12) := box5620_15_gram184_run0Rows.map Grid.ofRows
private theorem box5620_15_gram184_run0_eq : (box5620_15_gram183_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290219065a7a697a3977693609390739031)) = box5620_15_gram184_run0 := by decide +kernel

private def box5620_15_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram184_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290))).map Grid.toRows)
private def box5620_15_gram184_run8 : Option (Grid 12) := box5620_15_gram184_run8Rows.map Grid.ofRows
private theorem box5620_15_gram184_run8_eq : (box5620_15_gram184_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290)) = box5620_15_gram184_run8 := by decide +kernel

private def box5620_15_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram184_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a79276))).map Grid.toRows)
private def box5620_15_gram184_run16 : Option (Grid 12) := box5620_15_gram184_run16Rows.map Grid.ofRows
private theorem box5620_15_gram184_run16_eq : (box5620_15_gram184_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a2a2917590729092702130321032a79276)) = box5620_15_gram184_run16 := by decide +kernel

private def box5620_15_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram184_run16.bind (run row5620Orientation.signs 3 0x72a5a29595a2))).map Grid.toRows)
private def box5620_15_gram184_run24 : Option (Grid 12) := box5620_15_gram184_run24Rows.map Grid.ofRows
private theorem box5620_15_gram184_run24_eq : (box5620_15_gram184_run16.bind (run row5620Orientation.signs 3 0x72a5a29595a2)) = box5620_15_gram184_run24 := by decide +kernel

private theorem box5620_15_gram184_run : box5620_15_gram183_left.bind (run row5620Orientation.signs 27 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290219065a7a697a3977693609390739031) = box5620_15_gram184_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290219065a7a697a3977693609390739031 box5620_15_gram184_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290 box5620_15_gram184_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x72a5a29595a2a2917590729092702130321032a79276 box5620_15_gram184_run16_eq (box5620_15_gram184_run24_eq)))

def box5620_15_gram184 : Tree 12 := .close 27 0x72a5a29595a2a2917590729092702130321032a7927672a5a29595a25062a291926175907290219065a7a697a3977693609390739031
private theorem box5620_15_gram184_checked : box5620_15_gram184.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram183_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram184_run (by decide +kernel)

private def box5620_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram183_right.bind (run row5620Orientation.signs 1 0x9731))).map Grid.toRows)
private def box5620_15_gram185_run0 : Option (Grid 12) := box5620_15_gram185_run0Rows.map Grid.ofRows
private theorem box5620_15_gram185_run0_eq : (box5620_15_gram183_right.bind (run row5620Orientation.signs 1 0x9731)) = box5620_15_gram185_run0 := by decide +kernel

private theorem box5620_15_gram185_run : box5620_15_gram183_right.bind (run row5620Orientation.signs 1 0x9731) = box5620_15_gram185_run0 :=
  box5620_15_gram185_run0_eq

def box5620_15_gram185 : Tree 12 := .close 1 0x9731
private theorem box5620_15_gram185_checked : box5620_15_gram185.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram183_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram185_run (by decide +kernel)

def box5620_15_gram183 : Tree 12 := .split 6 0x95a2a29595a2a291a173a397 3 9 (-140350146490306) box5620_15_gram184 box5620_15_gram185
private theorem box5620_15_gram183_checked : box5620_15_gram183.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram179_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram183_run box5620_15_gram183_left_eq box5620_15_gram183_right_eq box5620_15_gram184_checked box5620_15_gram185_checked

def box5620_15_gram179 : Tree 12 := .split 23 0x50626032926121303296659292612130321032969261213032103296926121303210329692612130329671969261 7 9 (-86070898733552) box5620_15_gram180 box5620_15_gram183
private theorem box5620_15_gram179_checked : box5620_15_gram179.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram178_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram179_run box5620_15_gram179_left_eq box5620_15_gram179_right_eq box5620_15_gram180_checked box5620_15_gram183_checked

private def box5620_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram178_right.bind (run row5620Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5620_15_gram186_run0 : Option (Grid 12) := box5620_15_gram186_run0Rows.map Grid.ofRows
private theorem box5620_15_gram186_run0_eq : (box5620_15_gram178_right.bind (run row5620Orientation.signs 1 0x4391)) = box5620_15_gram186_run0 := by decide +kernel

private theorem box5620_15_gram186_run : box5620_15_gram178_right.bind (run row5620Orientation.signs 1 0x4391) = box5620_15_gram186_run0 :=
  box5620_15_gram186_run0_eq

private def box5620_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram186_run0 0 0 7 9 (-86070898733552) false).map Grid.toRows)
private def box5620_15_gram186_left : Option (Grid 12) := box5620_15_gram186_leftRows.map Grid.ofRows
private theorem box5620_15_gram186_left_eq : splitChild? row5620Orientation.signs box5620_15_gram186_run0 0 0 7 9 (-86070898733552) false = box5620_15_gram186_left := by decide +kernel

private def box5620_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram186_run0 0 0 7 9 (-86070898733552) true).map Grid.toRows)
private def box5620_15_gram186_right : Option (Grid 12) := box5620_15_gram186_rightRows.map Grid.ofRows
private theorem box5620_15_gram186_right_eq : splitChild? row5620Orientation.signs box5620_15_gram186_run0 0 0 7 9 (-86070898733552) true = box5620_15_gram186_right := by decide +kernel

private def box5620_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram186_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_15_gram187_run0 : Option (Grid 12) := box5620_15_gram187_run0Rows.map Grid.ofRows
private theorem box5620_15_gram187_run0_eq : (box5620_15_gram186_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_15_gram187_run0 := by decide +kernel

private theorem box5620_15_gram187_run : box5620_15_gram186_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_15_gram187_run0 :=
  box5620_15_gram187_run0_eq

private def box5620_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram187_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram187_left : Option (Grid 12) := box5620_15_gram187_leftRows.map Grid.ofRows
private theorem box5620_15_gram187_left_eq : splitChild? row5620Orientation.signs box5620_15_gram187_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram187_left := by decide +kernel

private def box5620_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram187_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram187_right : Option (Grid 12) := box5620_15_gram187_rightRows.map Grid.ofRows
private theorem box5620_15_gram187_right_eq : splitChild? row5620Orientation.signs box5620_15_gram187_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram187_right := by decide +kernel

private def box5620_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram187_left.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2219065a7a697a3977693a29390739063))).map Grid.toRows)
private def box5620_15_gram188_run0 : Option (Grid 12) := box5620_15_gram188_run0Rows.map Grid.ofRows
private theorem box5620_15_gram188_run0_eq : (box5620_15_gram187_left.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2219065a7a697a3977693a29390739063)) = box5620_15_gram188_run0 := by decide +kernel

private def box5620_15_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2))).map Grid.toRows)
private def box5620_15_gram188_run8 : Option (Grid 12) := box5620_15_gram188_run8Rows.map Grid.ofRows
private theorem box5620_15_gram188_run8_eq : (box5620_15_gram188_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2)) = box5620_15_gram188_run8 := by decide +kernel

private def box5620_15_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a2))).map Grid.toRows)
private def box5620_15_gram188_run16 : Option (Grid 12) := box5620_15_gram188_run16Rows.map Grid.ofRows
private theorem box5620_15_gram188_run16_eq : (box5620_15_gram188_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a2)) = box5620_15_gram188_run16 := by decide +kernel

private def box5620_15_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run16.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7))).map Grid.toRows)
private def box5620_15_gram188_run24 : Option (Grid 12) := box5620_15_gram188_run24Rows.map Grid.ofRows
private theorem box5620_15_gram188_run24_eq : (box5620_15_gram188_run16.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7)) = box5620_15_gram188_run24 := by decide +kernel

private def box5620_15_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run24.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590))).map Grid.toRows)
private def box5620_15_gram188_run32 : Option (Grid 12) := box5620_15_gram188_run32Rows.map Grid.ofRows
private theorem box5620_15_gram188_run32_eq : (box5620_15_gram188_run24.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590)) = box5620_15_gram188_run32 := by decide +kernel

private def box5620_15_gram188_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run32.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062))).map Grid.toRows)
private def box5620_15_gram188_run40 : Option (Grid 12) := box5620_15_gram188_run40Rows.map Grid.ofRows
private theorem box5620_15_gram188_run40_eq : (box5620_15_gram188_run32.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062)) = box5620_15_gram188_run40 := by decide +kernel

private def box5620_15_gram188_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run40.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a2))).map Grid.toRows)
private def box5620_15_gram188_run48 : Option (Grid 12) := box5620_15_gram188_run48Rows.map Grid.ofRows
private theorem box5620_15_gram188_run48_eq : (box5620_15_gram188_run40.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a2)) = box5620_15_gram188_run48 := by decide +kernel

private def box5620_15_gram188_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run48.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a2957293))).map Grid.toRows)
private def box5620_15_gram188_run56 : Option (Grid 12) := box5620_15_gram188_run56Rows.map Grid.ofRows
private theorem box5620_15_gram188_run56_eq : (box5620_15_gram188_run48.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a2957293)) = box5620_15_gram188_run56 := by decide +kernel

private def box5620_15_gram188_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run56.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a2607250627590))).map Grid.toRows)
private def box5620_15_gram188_run64 : Option (Grid 12) := box5620_15_gram188_run64Rows.map Grid.ofRows
private theorem box5620_15_gram188_run64_eq : (box5620_15_gram188_run56.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a2607250627590)) = box5620_15_gram188_run64 := by decide +kernel

private def box5620_15_gram188_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run64.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a2979276))).map Grid.toRows)
private def box5620_15_gram188_run72 : Option (Grid 12) := box5620_15_gram188_run72Rows.map Grid.ofRows
private theorem box5620_15_gram188_run72_eq : (box5620_15_gram188_run64.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a2979276)) = box5620_15_gram188_run72 := by decide +kernel

private def box5620_15_gram188_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram188_run72.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a2957293))).map Grid.toRows)
private def box5620_15_gram188_run80 : Option (Grid 12) := box5620_15_gram188_run80Rows.map Grid.ofRows
private theorem box5620_15_gram188_run80_eq : (box5620_15_gram188_run72.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a2957293)) = box5620_15_gram188_run80 := by decide +kernel

private theorem box5620_15_gram188_run : box5620_15_gram187_left.bind (run row5620Orientation.signs 88 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2219065a7a697a3977693a29390739063) = box5620_15_gram188_run80 :=
  run_from_eq row5620Orientation.signs 8 80 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2219065a7a697a3977693a29390739063 box5620_15_gram188_run0_eq (run_from_eq row5620Orientation.signs 8 72 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2 box5620_15_gram188_run8_eq (run_from_eq row5620Orientation.signs 8 64 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a2 box5620_15_gram188_run16_eq (run_from_eq row5620Orientation.signs 8 56 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7 box5620_15_gram188_run24_eq (run_from_eq row5620Orientation.signs 8 48 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a250627590 box5620_15_gram188_run32_eq (run_from_eq row5620Orientation.signs 8 40 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062 box5620_15_gram188_run40_eq (run_from_eq row5620Orientation.signs 8 32 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a2 box5620_15_gram188_run48_eq (run_from_eq row5620Orientation.signs 8 24 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a2957293 box5620_15_gram188_run56_eq (run_from_eq row5620Orientation.signs 8 16 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a2607250627590 box5620_15_gram188_run64_eq (run_from_eq row5620Orientation.signs 8 8 0x7132213032103297927672a5a295729395a2719275902130321032a7a2979276 box5620_15_gram188_run72_eq (box5620_15_gram188_run80_eq))))))))))

def box5620_15_gram188 : Tree 12 := .close 88 0x7132213032103297927672a5a295729395a2719275902130321032a7a297927672a5a2957293906395a26072506275902130321065a7a297329772a5a295729395a275902130a297329772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a5a29595a25062759065a7a29772a595a27590a295a293729395a25062a2613210a295a1736073716395a2219065a7a697a3977693a29390739063
private theorem box5620_15_gram188_checked : box5620_15_gram188.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram188_run (by decide +kernel)

private def box5620_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram187_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2213065a7a697a39732967693a2939063))).map Grid.toRows)
private def box5620_15_gram189_run0 : Option (Grid 12) := box5620_15_gram189_run0Rows.map Grid.ofRows
private theorem box5620_15_gram189_run0_eq : (box5620_15_gram187_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2213065a7a697a39732967693a2939063)) = box5620_15_gram189_run0 := by decide +kernel

private def box5620_15_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2))).map Grid.toRows)
private def box5620_15_gram189_run8 : Option (Grid 12) := box5620_15_gram189_run8Rows.map Grid.ofRows
private theorem box5620_15_gram189_run8_eq : (box5620_15_gram189_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2)) = box5620_15_gram189_run8 := by decide +kernel

private def box5620_15_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a063))).map Grid.toRows)
private def box5620_15_gram189_run16 : Option (Grid 12) := box5620_15_gram189_run16Rows.map Grid.ofRows
private theorem box5620_15_gram189_run16_eq : (box5620_15_gram189_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a063)) = box5620_15_gram189_run16 := by decide +kernel

private def box5620_15_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a2))).map Grid.toRows)
private def box5620_15_gram189_run24 : Option (Grid 12) := box5620_15_gram189_run24Rows.map Grid.ofRows
private theorem box5620_15_gram189_run24_eq : (box5620_15_gram189_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a2)) = box5620_15_gram189_run24 := by decide +kernel

private def box5620_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a250626032))).map Grid.toRows)
private def box5620_15_gram189_run32 : Option (Grid 12) := box5620_15_gram189_run32Rows.map Grid.ofRows
private theorem box5620_15_gram189_run32_eq : (box5620_15_gram189_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a250626032)) = box5620_15_gram189_run32 := by decide +kernel

private def box5620_15_gram189_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130))).map Grid.toRows)
private def box5620_15_gram189_run40 : Option (Grid 12) := box5620_15_gram189_run40Rows.map Grid.ofRows
private theorem box5620_15_gram189_run40_eq : (box5620_15_gram189_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130)) = box5620_15_gram189_run40 := by decide +kernel

private def box5620_15_gram189_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram189_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297))).map Grid.toRows)
private def box5620_15_gram189_run48 : Option (Grid 12) := box5620_15_gram189_run48Rows.map Grid.ofRows
private theorem box5620_15_gram189_run48_eq : (box5620_15_gram189_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a2973297)) = box5620_15_gram189_run48 := by decide +kernel

private theorem box5620_15_gram189_run : box5620_15_gram187_right.bind (run row5620Orientation.signs 56 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2213065a7a697a39732967693a2939063) = box5620_15_gram189_run48 :=
  run_from_eq row5620Orientation.signs 8 48 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2213065a7a697a39732967693a2939063 box5620_15_gram189_run0_eq (run_from_eq row5620Orientation.signs 8 40 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2 box5620_15_gram189_run8_eq (run_from_eq row5620Orientation.signs 8 32 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a063 box5620_15_gram189_run16_eq (run_from_eq row5620Orientation.signs 8 24 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a2 box5620_15_gram189_run24_eq (run_from_eq row5620Orientation.signs 8 16 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a250626032 box5620_15_gram189_run32_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130 box5620_15_gram189_run40_eq (box5620_15_gram189_run48_eq))))))

def box5620_15_gram189 : Tree 12 := .close 56 0x72a5a295729395a275903210a2973297927672a5a295729395a250a275902130a297329772a5a295729395a25062603275903210a29772a5a295a293729395a250626032759021303210a295a293a06395a25062603221303210a295a29395a2213065a7a697a39732967693a2939063
private theorem box5620_15_gram189_checked : box5620_15_gram189.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram189_run (by decide +kernel)

def box5620_15_gram187 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 3 9 (-140350146490306) box5620_15_gram188 box5620_15_gram189
private theorem box5620_15_gram187_checked : box5620_15_gram187.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram186_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram187_run box5620_15_gram187_left_eq box5620_15_gram187_right_eq box5620_15_gram188_checked box5620_15_gram189_checked

private def box5620_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram186_right.bind (run row5620Orientation.signs 6 0xa0635062a397609776939073))).map Grid.toRows)
private def box5620_15_gram190_run0 : Option (Grid 12) := box5620_15_gram190_run0Rows.map Grid.ofRows
private theorem box5620_15_gram190_run0_eq : (box5620_15_gram186_right.bind (run row5620Orientation.signs 6 0xa0635062a397609776939073)) = box5620_15_gram190_run0 := by decide +kernel

private theorem box5620_15_gram190_run : box5620_15_gram186_right.bind (run row5620Orientation.signs 6 0xa0635062a397609776939073) = box5620_15_gram190_run0 :=
  box5620_15_gram190_run0_eq

private def box5620_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram190_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram190_left : Option (Grid 12) := box5620_15_gram190_leftRows.map Grid.ofRows
private theorem box5620_15_gram190_left_eq : splitChild? row5620Orientation.signs box5620_15_gram190_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram190_left := by decide +kernel

private def box5620_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram190_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram190_right : Option (Grid 12) := box5620_15_gram190_rightRows.map Grid.ofRows
private theorem box5620_15_gram190_right_eq : splitChild? row5620Orientation.signs box5620_15_gram190_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram190_right := by decide +kernel

private def box5620_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram190_left.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7a697a397a09776937093609390739063))).map Grid.toRows)
private def box5620_15_gram191_run0 : Option (Grid 12) := box5620_15_gram191_run0Rows.map Grid.ofRows
private theorem box5620_15_gram191_run0_eq : (box5620_15_gram190_left.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7a697a397a09776937093609390739063)) = box5620_15_gram191_run0 := by decide +kernel

private def box5620_15_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram191_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7))).map Grid.toRows)
private def box5620_15_gram191_run8 : Option (Grid 12) := box5620_15_gram191_run8Rows.map Grid.ofRows
private theorem box5620_15_gram191_run8_eq : (box5620_15_gram191_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7)) = box5620_15_gram191_run8 := by decide +kernel

private def box5620_15_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram191_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590))).map Grid.toRows)
private def box5620_15_gram191_run16 : Option (Grid 12) := box5620_15_gram191_run16Rows.map Grid.ofRows
private theorem box5620_15_gram191_run16_eq : (box5620_15_gram191_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590)) = box5620_15_gram191_run16 := by decide +kernel

private def box5620_15_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram191_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a2979276))).map Grid.toRows)
private def box5620_15_gram191_run24 : Option (Grid 12) := box5620_15_gram191_run24Rows.map Grid.ofRows
private theorem box5620_15_gram191_run24_eq : (box5620_15_gram191_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a29595a2759072909270a2979276)) = box5620_15_gram191_run24 := by decide +kernel

private def box5620_15_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram191_run24.bind (run row5620Orientation.signs 2 0x97209276))).map Grid.toRows)
private def box5620_15_gram191_run32 : Option (Grid 12) := box5620_15_gram191_run32Rows.map Grid.ofRows
private theorem box5620_15_gram191_run32_eq : (box5620_15_gram191_run24.bind (run row5620Orientation.signs 2 0x97209276)) = box5620_15_gram191_run32 := by decide +kernel

private theorem box5620_15_gram191_run : box5620_15_gram190_left.bind (run row5620Orientation.signs 34 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7a697a397a09776937093609390739063) = box5620_15_gram191_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7a697a397a09776937093609390739063 box5620_15_gram191_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7 box5620_15_gram191_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590 box5620_15_gram191_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x9720927672a5a29595a2759072909270a2979276 box5620_15_gram191_run24_eq (box5620_15_gram191_run32_eq))))

def box5620_15_gram191 : Tree 12 := .close 34 0x9720927672a5a29595a2759072909270a297927672a55062759065a7a295a26195a07590a1737163a063506295a07290219065a7a697a397a09776937093609390739063
private theorem box5620_15_gram191_checked : box5620_15_gram191.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram191_run (by decide +kernel)

private def box5620_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram190_right.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a06350622130321060734091213065a7a697a397329676939063))).map Grid.toRows)
private def box5620_15_gram192_run0 : Option (Grid 12) := box5620_15_gram192_run0Rows.map Grid.ofRows
private theorem box5620_15_gram192_run0_eq : (box5620_15_gram190_right.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a06350622130321060734091213065a7a697a397329676939063)) = box5620_15_gram192_run0 := by decide +kernel

private def box5620_15_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run0.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a0635062213032106073))).map Grid.toRows)
private def box5620_15_gram192_run8 : Option (Grid 12) := box5620_15_gram192_run8Rows.map Grid.ofRows
private theorem box5620_15_gram192_run8_eq : (box5620_15_gram192_run0.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a0635062213032106073)) = box5620_15_gram192_run8 := by decide +kernel

private def box5620_15_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run8.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a295))).map Grid.toRows)
private def box5620_15_gram192_run16 : Option (Grid 12) := box5620_15_gram192_run16Rows.map Grid.ofRows
private theorem box5620_15_gram192_run16_eq : (box5620_15_gram192_run8.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a295)) = box5620_15_gram192_run16 := by decide +kernel

private def box5620_15_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run16.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2))).map Grid.toRows)
private def box5620_15_gram192_run24 : Option (Grid 12) := box5620_15_gram192_run24Rows.map Grid.ofRows
private theorem box5620_15_gram192_run24_eq : (box5620_15_gram192_run16.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2)) = box5620_15_gram192_run24 := by decide +kernel

private def box5620_15_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run24.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295))).map Grid.toRows)
private def box5620_15_gram192_run32 : Option (Grid 12) := box5620_15_gram192_run32Rows.map Grid.ofRows
private theorem box5620_15_gram192_run32_eq : (box5620_15_gram192_run24.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295)) = box5620_15_gram192_run32 := by decide +kernel

private def box5620_15_gram192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run32.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297))).map Grid.toRows)
private def box5620_15_gram192_run40 : Option (Grid 12) := box5620_15_gram192_run40Rows.map Grid.ofRows
private theorem box5620_15_gram192_run40_eq : (box5620_15_gram192_run32.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297)) = box5620_15_gram192_run40 := by decide +kernel

private def box5620_15_gram192_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run40.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210))).map Grid.toRows)
private def box5620_15_gram192_run48 : Option (Grid 12) := box5620_15_gram192_run48Rows.map Grid.ofRows
private theorem box5620_15_gram192_run48_eq : (box5620_15_gram192_run40.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210)) = box5620_15_gram192_run48 := by decide +kernel

private def box5620_15_gram192_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run48.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a295))).map Grid.toRows)
private def box5620_15_gram192_run56 : Option (Grid 12) := box5620_15_gram192_run56Rows.map Grid.ofRows
private theorem box5620_15_gram192_run56_eq : (box5620_15_gram192_run48.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a295)) = box5620_15_gram192_run56 := by decide +kernel

private def box5620_15_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run56.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a260725062983260324291))).map Grid.toRows)
private def box5620_15_gram192_run64 : Option (Grid 12) := box5620_15_gram192_run64Rows.map Grid.ofRows
private theorem box5620_15_gram192_run64_eq : (box5620_15_gram192_run56.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a260725062983260324291)) = box5620_15_gram192_run64 := by decide +kernel

private def box5620_15_gram192_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run64.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293))).map Grid.toRows)
private def box5620_15_gram192_run72 : Option (Grid 12) := box5620_15_gram192_run72Rows.map Grid.ofRows
private theorem box5620_15_gram192_run72_eq : (box5620_15_gram192_run64.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293)) = box5620_15_gram192_run72 := by decide +kernel

private def box5620_15_gram192_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run72.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a07590))).map Grid.toRows)
private def box5620_15_gram192_run80 : Option (Grid 12) := box5620_15_gram192_run80Rows.map Grid.ofRows
private theorem box5620_15_gram192_run80_eq : (box5620_15_gram192_run72.bind (run row5620Orientation.signs 8 0xa2973297927672a5a295829472937093428390636072429195a07590)) = box5620_15_gram192_run80 := by decide +kernel

private def box5620_15_gram192_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_run80.bind (run row5620Orientation.signs 6 0xa2973297927672a5a2958294))).map Grid.toRows)
private def box5620_15_gram192_run88 : Option (Grid 12) := box5620_15_gram192_run88Rows.map Grid.ofRows
private theorem box5620_15_gram192_run88_eq : (box5620_15_gram192_run80.bind (run row5620Orientation.signs 6 0xa2973297927672a5a2958294)) = box5620_15_gram192_run88 := by decide +kernel

private theorem box5620_15_gram192_run : box5620_15_gram190_right.bind (run row5620Orientation.signs 94 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a06350622130321060734091213065a7a697a397329676939063) = box5620_15_gram192_run88 :=
  run_from_eq row5620Orientation.signs 8 86 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a06350622130321060734091213065a7a697a397329676939063 box5620_15_gram192_run0_eq (run_from_eq row5620Orientation.signs 8 78 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a0635062213032106073 box5620_15_gram192_run8_eq (run_from_eq row5620Orientation.signs 8 70 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a295 box5620_15_gram192_run16_eq (run_from_eq row5620Orientation.signs 8 62 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2 box5620_15_gram192_run24_eq (run_from_eq row5620Orientation.signs 8 54 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295 box5620_15_gram192_run32_eq (run_from_eq row5620Orientation.signs 8 46 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297 box5620_15_gram192_run40_eq (run_from_eq row5620Orientation.signs 8 38 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210 box5620_15_gram192_run48_eq (run_from_eq row5620Orientation.signs 8 30 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a295 box5620_15_gram192_run56_eq (run_from_eq row5620Orientation.signs 8 22 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a260725062983260324291 box5620_15_gram192_run64_eq (run_from_eq row5620Orientation.signs 8 14 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293 box5620_15_gram192_run72_eq (run_from_eq row5620Orientation.signs 8 6 0xa2973297927672a5a295829472937093428390636072429195a07590 box5620_15_gram192_run80_eq (box5620_15_gram192_run88_eq)))))))))))

private def box5620_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram192_run88 0 0 1 9 (53489150603170) false).map Grid.toRows)
private def box5620_15_gram192_left : Option (Grid 12) := box5620_15_gram192_leftRows.map Grid.ofRows
private theorem box5620_15_gram192_left_eq : splitChild? row5620Orientation.signs box5620_15_gram192_run88 0 0 1 9 (53489150603170) false = box5620_15_gram192_left := by decide +kernel

private def box5620_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram192_run88 0 0 1 9 (53489150603170) true).map Grid.toRows)
private def box5620_15_gram192_right : Option (Grid 12) := box5620_15_gram192_rightRows.map Grid.ofRows
private theorem box5620_15_gram192_right_eq : splitChild? row5620Orientation.signs box5620_15_gram192_run88 0 0 1 9 (53489150603170) true = box5620_15_gram192_right := by decide +kernel

private def box5620_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_left.bind (run row5620Orientation.signs 6 0x72a5a2957293759092703210))).map Grid.toRows)
private def box5620_15_gram193_run0 : Option (Grid 12) := box5620_15_gram193_run0Rows.map Grid.ofRows
private theorem box5620_15_gram193_run0_eq : (box5620_15_gram192_left.bind (run row5620Orientation.signs 6 0x72a5a2957293759092703210)) = box5620_15_gram193_run0 := by decide +kernel

private theorem box5620_15_gram193_run : box5620_15_gram192_left.bind (run row5620Orientation.signs 6 0x72a5a2957293759092703210) = box5620_15_gram193_run0 :=
  box5620_15_gram193_run0_eq

def box5620_15_gram193 : Tree 12 := .close 6 0x72a5a2957293759092703210
private theorem box5620_15_gram193_checked : box5620_15_gram193.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram193_run (by decide +kernel)

private def box5620_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram192_right.bind (run row5620Orientation.signs 8 0x826382438342429192414321927021303210))).map Grid.toRows)
private def box5620_15_gram194_run0 : Option (Grid 12) := box5620_15_gram194_run0Rows.map Grid.ofRows
private theorem box5620_15_gram194_run0_eq : (box5620_15_gram192_right.bind (run row5620Orientation.signs 8 0x826382438342429192414321927021303210)) = box5620_15_gram194_run0 := by decide +kernel

private def box5620_15_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram194_run0.bind (run row5620Orientation.signs 1 0x8263))).map Grid.toRows)
private def box5620_15_gram194_run8 : Option (Grid 12) := box5620_15_gram194_run8Rows.map Grid.ofRows
private theorem box5620_15_gram194_run8_eq : (box5620_15_gram194_run0.bind (run row5620Orientation.signs 1 0x8263)) = box5620_15_gram194_run8 := by decide +kernel

private theorem box5620_15_gram194_run : box5620_15_gram192_right.bind (run row5620Orientation.signs 9 0x826382438342429192414321927021303210) = box5620_15_gram194_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x826382438342429192414321927021303210 box5620_15_gram194_run0_eq (box5620_15_gram194_run8_eq)

def box5620_15_gram194 : Tree 12 := .close 9 0x826382438342429192414321927021303210
private theorem box5620_15_gram194_checked : box5620_15_gram194.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram194_run (by decide +kernel)

def box5620_15_gram192 : Tree 12 := .split 94 0xa2973297927672a5a295829472937093428390636072429195a0759021303210a2973297839672a582947293a063906395a2607250629832603242917590423021303210a297329772a5a2958293729395a250626032759021303210a297329772a5a29595a275902130a297329772a5a29595a27590a29772a5a295729395a275903210a29772a5a29595a2a29772a5a2937293759021303210a29595a021303210a06350622130321060734091213065a7a697a397329676939063 1 9 (53489150603170) box5620_15_gram193 box5620_15_gram194
private theorem box5620_15_gram192_checked : box5620_15_gram192.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram190_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram192_run box5620_15_gram192_left_eq box5620_15_gram192_right_eq box5620_15_gram193_checked box5620_15_gram194_checked

def box5620_15_gram190 : Tree 12 := .split 6 0xa0635062a397609776939073 3 9 (-140350146490306) box5620_15_gram191 box5620_15_gram192
private theorem box5620_15_gram190_checked : box5620_15_gram190.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram186_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram190_run box5620_15_gram190_left_eq box5620_15_gram190_right_eq box5620_15_gram191_checked box5620_15_gram192_checked

def box5620_15_gram186 : Tree 12 := .split 1 0x4391 7 9 (-86070898733552) box5620_15_gram187 box5620_15_gram190
private theorem box5620_15_gram186_checked : box5620_15_gram186.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram178_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram186_run box5620_15_gram186_left_eq box5620_15_gram186_right_eq box5620_15_gram187_checked box5620_15_gram190_checked

def box5620_15_gram178 : Tree 12 := .split 7 0x3210213032104290213032969063 1 9 (45618224386647) box5620_15_gram179 box5620_15_gram186
private theorem box5620_15_gram178_checked : box5620_15_gram178.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram170_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram178_run box5620_15_gram178_left_eq box5620_15_gram178_right_eq box5620_15_gram179_checked box5620_15_gram186_checked

def box5620_15_gram170 : Tree 12 := .split 1 0x9073 3 9 (-150257105227325) box5620_15_gram171 box5620_15_gram178
theorem box5620_15_gram170_checked : box5620_15_gram170.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram140_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram170_run box5620_15_gram170_left_eq box5620_15_gram170_right_eq box5620_15_gram171_checked box5620_15_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

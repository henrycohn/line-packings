module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram148_right.bind (run row21995Orientation.signs 4 0x2153325021505310))).map Grid.toRows)
private def box21995_14_gram166_run0 : Option (Grid 12) := box21995_14_gram166_run0Rows.map Grid.ofRows
private theorem box21995_14_gram166_run0_eq : (box21995_14_gram148_right.bind (run row21995Orientation.signs 4 0x2153325021505310)) = box21995_14_gram166_run0 := by decide +kernel

private theorem box21995_14_gram166_run : box21995_14_gram148_right.bind (run row21995Orientation.signs 4 0x2153325021505310) = box21995_14_gram166_run0 :=
  box21995_14_gram166_run0_eq

private def box21995_14_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram166_run0 0 0 1 11 (88248378702519) false).map Grid.toRows)
private def box21995_14_gram166_left : Option (Grid 12) := box21995_14_gram166_leftRows.map Grid.ofRows
private theorem box21995_14_gram166_left_eq : splitChild? row21995Orientation.signs box21995_14_gram166_run0 0 0 1 11 (88248378702519) false = box21995_14_gram166_left := by decide +kernel

private def box21995_14_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram166_run0 0 0 1 11 (88248378702519) true).map Grid.toRows)
private def box21995_14_gram166_right : Option (Grid 12) := box21995_14_gram166_rightRows.map Grid.ofRows
private theorem box21995_14_gram166_right_eq : splitChild? row21995Orientation.signs box21995_14_gram166_run0 0 0 1 11 (88248378702519) true = box21995_14_gram166_right := by decide +kernel

private def box21995_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram166_left.bind (run row21995Orientation.signs 9 0x85b140b1b460b690a3b8a8b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram167_run0 : Option (Grid 12) := box21995_14_gram167_run0Rows.map Grid.ofRows
private theorem box21995_14_gram167_run0_eq : (box21995_14_gram166_left.bind (run row21995Orientation.signs 9 0x85b140b1b460b690a3b8a8b2b351b251b051)) = box21995_14_gram167_run0 := by decide +kernel

private theorem box21995_14_gram167_run : box21995_14_gram166_left.bind (run row21995Orientation.signs 9 0x85b140b1b460b690a3b8a8b2b351b251b051) = box21995_14_gram167_run0 :=
  box21995_14_gram167_run0_eq

private def box21995_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram167_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram167_left : Option (Grid 12) := box21995_14_gram167_leftRows.map Grid.ofRows
private theorem box21995_14_gram167_left_eq : splitChild? row21995Orientation.signs box21995_14_gram167_run0 0 0 0 5 (203958529519055) false = box21995_14_gram167_left := by decide +kernel

private def box21995_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram167_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram167_right : Option (Grid 12) := box21995_14_gram167_rightRows.map Grid.ofRows
private theorem box21995_14_gram167_right_eq : splitChild? row21995Orientation.signs box21995_14_gram167_run0 0 0 0 5 (203958529519055) true = box21995_14_gram167_right := by decide +kernel

private def box21995_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram167_left.bind (run row21995Orientation.signs 32 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1435143b091b0b4a0b4909460a3b8a1b8a1b598b3a5b3a0b390838253815354b140b1b4a0b3103210a3b898b3a0b38053a8b2a0b280b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram168_run0 : Option (Grid 12) := box21995_14_gram168_run0Rows.map Grid.ofRows
private theorem box21995_14_gram168_run0_eq : (box21995_14_gram167_left.bind (run row21995Orientation.signs 32 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1435143b091b0b4a0b4909460a3b8a1b8a1b598b3a5b3a0b390838253815354b140b1b4a0b3103210a3b898b3a0b38053a8b2a0b280b1b351b251b05121505310)) = box21995_14_gram168_run0 := by decide +kernel

private def box21995_14_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram168_run0.bind (run row21995Orientation.signs 32 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1))).map Grid.toRows)
private def box21995_14_gram168_run32 : Option (Grid 12) := box21995_14_gram168_run32Rows.map Grid.ofRows
private theorem box21995_14_gram168_run32_eq : (box21995_14_gram168_run0.bind (run row21995Orientation.signs 32 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1)) = box21995_14_gram168_run32 := by decide +kernel

private def box21995_14_gram168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram168_run32.bind (run row21995Orientation.signs 19 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481))).map Grid.toRows)
private def box21995_14_gram168_run64 : Option (Grid 12) := box21995_14_gram168_run64Rows.map Grid.ofRows
private theorem box21995_14_gram168_run64_eq : (box21995_14_gram168_run32.bind (run row21995Orientation.signs 19 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481)) = box21995_14_gram168_run64 := by decide +kernel

private theorem box21995_14_gram168_run : box21995_14_gram167_left.bind (run row21995Orientation.signs 83 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1435143b091b0b4a0b4909460a3b8a1b8a1b598b3a5b3a0b390838253815354b140b1b4a0b3103210a3b898b3a0b38053a8b2a0b280b1b351b251b05121505310) = box21995_14_gram168_run64 :=
  run_from_eq row21995Orientation.signs 32 51 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1435143b091b0b4a0b4909460a3b8a1b8a1b598b3a5b3a0b390838253815354b140b1b4a0b3103210a3b898b3a0b38053a8b2a0b280b1b351b251b05121505310 box21995_14_gram168_run0_eq (run_from_eq row21995Orientation.signs 32 19 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1 box21995_14_gram168_run32_eq (box21995_14_gram168_run64_eq))

def box21995_14_gram168 : Tree 12 := .close 83 0x4362634243814351423184ba81ba63b943b8a1b84296a1b481b48153a8b185b184b154b1b481b4909460b64084ba81baa1b4a8b140b1b481b490946084baa1b48153a8b185b140b194b0b4a0b4909460a1b440b18491b4a0b4909460a0b384939283908340b1435143b091b0b4a0b4909460a3b8a1b8a1b598b3a5b3a0b390838253815354b140b1b4a0b3103210a3b898b3a0b38053a8b2a0b280b1b351b251b05121505310
private theorem box21995_14_gram168_checked : box21995_14_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram167_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram168_run (by decide +kernel)

private def box21995_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram167_right.bind (run row21995Orientation.signs 32 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a05490838053a53285b154b140b1b4a0b4909460a2b3a0b39283908382538153805385b140b1b4a0a3b898b3a0b38153a8b2a3b2a0b240b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram169_run0 : Option (Grid 12) := box21995_14_gram169_run0Rows.map Grid.ofRows
private theorem box21995_14_gram169_run0_eq : (box21995_14_gram167_right.bind (run row21995Orientation.signs 32 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a05490838053a53285b154b140b1b4a0b4909460a2b3a0b39283908382538153805385b140b1b4a0a3b898b3a0b38153a8b2a3b2a0b240b1b351b251b051325021505310)) = box21995_14_gram169_run0 := by decide +kernel

private def box21995_14_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram169_run0.bind (run row21995Orientation.signs 17 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a0549083))).map Grid.toRows)
private def box21995_14_gram169_run32 : Option (Grid 12) := box21995_14_gram169_run32Rows.map Grid.ofRows
private theorem box21995_14_gram169_run32_eq : (box21995_14_gram169_run0.bind (run row21995Orientation.signs 17 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a0549083)) = box21995_14_gram169_run32 := by decide +kernel

private theorem box21995_14_gram169_run : box21995_14_gram167_right.bind (run row21995Orientation.signs 49 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a05490838053a53285b154b140b1b4a0b4909460a2b3a0b39283908382538153805385b140b1b4a0a3b898b3a0b38153a8b2a3b2a0b240b1b351b251b051325021505310) = box21995_14_gram169_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a05490838053a53285b154b140b1b4a0b4909460a2b3a0b39283908382538153805385b140b1b4a0a3b898b3a0b38153a8b2a3b2a0b240b1b351b251b051325021505310 box21995_14_gram169_run0_eq (box21995_14_gram169_run32_eq)

def box21995_14_gram169 : Tree 12 := .close 49 0x219691a461a4a69494b091b061b0b4a0b690a6909460a940a1b8a1b4a0b4a05490838053a53285b154b140b1b4a0b4909460a2b3a0b39283908382538153805385b140b1b4a0a3b898b3a0b38153a8b2a3b2a0b240b1b351b251b051325021505310
private theorem box21995_14_gram169_checked : box21995_14_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram167_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram169_run (by decide +kernel)

def box21995_14_gram167 : Tree 12 := .split 9 0x85b140b1b460b690a3b8a8b2b351b251b051 0 5 (203958529519055) box21995_14_gram168 box21995_14_gram169
private theorem box21995_14_gram167_checked : box21995_14_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram166_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram167_run box21995_14_gram167_left_eq box21995_14_gram167_right_eq box21995_14_gram168_checked box21995_14_gram169_checked

private def box21995_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram166_right.bind (run row21995Orientation.signs 10 0x85b154b1b460b690a3b898b3a8b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram170_run0 : Option (Grid 12) := box21995_14_gram170_run0Rows.map Grid.ofRows
private theorem box21995_14_gram170_run0_eq : (box21995_14_gram166_right.bind (run row21995Orientation.signs 10 0x85b154b1b460b690a3b898b3a8b2b351b251b051)) = box21995_14_gram170_run0 := by decide +kernel

private theorem box21995_14_gram170_run : box21995_14_gram166_right.bind (run row21995Orientation.signs 10 0x85b154b1b460b690a3b898b3a8b2b351b251b051) = box21995_14_gram170_run0 :=
  box21995_14_gram170_run0_eq

private def box21995_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram170_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram170_left : Option (Grid 12) := box21995_14_gram170_leftRows.map Grid.ofRows
private theorem box21995_14_gram170_left_eq : splitChild? row21995Orientation.signs box21995_14_gram170_run0 0 0 0 5 (203958529519055) false = box21995_14_gram170_left := by decide +kernel

private def box21995_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram170_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram170_right : Option (Grid 12) := box21995_14_gram170_rightRows.map Grid.ofRows
private theorem box21995_14_gram170_right_eq : splitChild? row21995Orientation.signs box21995_14_gram170_run0 0 0 0 5 (203958529519055) true = box21995_14_gram170_right := by decide +kernel

private def box21995_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram170_left.bind (run row21995Orientation.signs 32 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1435143b091b0b4a0b690b4609460a2b3a0b3908354b140b1b4a0b690a3b898b3a0b390838253b3103210a3b88053a8b2a3b2a0b280b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram171_run0 : Option (Grid 12) := box21995_14_gram171_run0Rows.map Grid.ofRows
private theorem box21995_14_gram171_run0_eq : (box21995_14_gram170_left.bind (run row21995Orientation.signs 32 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1435143b091b0b4a0b690b4609460a2b3a0b3908354b140b1b4a0b690a3b898b3a0b390838253b3103210a3b88053a8b2a3b2a0b280b1b351b251b05121505310)) = box21995_14_gram171_run0 := by decide +kernel

private def box21995_14_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram171_run0.bind (run row21995Orientation.signs 18 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1))).map Grid.toRows)
private def box21995_14_gram171_run32 : Option (Grid 12) := box21995_14_gram171_run32Rows.map Grid.ofRows
private theorem box21995_14_gram171_run32_eq : (box21995_14_gram171_run0.bind (run row21995Orientation.signs 18 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1)) = box21995_14_gram171_run32 := by decide +kernel

private theorem box21995_14_gram171_run : box21995_14_gram170_left.bind (run row21995Orientation.signs 50 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1435143b091b0b4a0b690b4609460a2b3a0b3908354b140b1b4a0b690a3b898b3a0b390838253b3103210a3b88053a8b2a3b2a0b280b1b351b251b05121505310) = box21995_14_gram171_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1435143b091b0b4a0b690b4609460a2b3a0b3908354b140b1b4a0b690a3b898b3a0b390838253b3103210a3b88053a8b2a3b2a0b280b1b351b251b05121505310 box21995_14_gram171_run0_eq (box21995_14_gram171_run32_eq)

private def box21995_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram171_run32 0 0 1 11 (90951561268147) false).map Grid.toRows)
private def box21995_14_gram171_left : Option (Grid 12) := box21995_14_gram171_leftRows.map Grid.ofRows
private theorem box21995_14_gram171_left_eq : splitChild? row21995Orientation.signs box21995_14_gram171_run32 0 0 1 11 (90951561268147) false = box21995_14_gram171_left := by decide +kernel

private def box21995_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram171_run32 0 0 1 11 (90951561268147) true).map Grid.toRows)
private def box21995_14_gram171_right : Option (Grid 12) := box21995_14_gram171_rightRows.map Grid.ofRows
private theorem box21995_14_gram171_right_eq : splitChild? row21995Orientation.signs box21995_14_gram171_run32 0 0 1 11 (90951561268147) true = box21995_14_gram171_right := by decide +kernel

private def box21995_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram171_left.bind (run row21995Orientation.signs 32 0xa0434382a34242b1a0b143214296a1b4928394b0b4a0b4909460a3b8a85498b3a0b39083a53284b154b140b1b4a0b460b31084baa3b898b3a5b3a2b3a0b3a8b240b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram172_run0 : Option (Grid 12) := box21995_14_gram172_run0Rows.map Grid.ofRows
private theorem box21995_14_gram172_run0_eq : (box21995_14_gram171_left.bind (run row21995Orientation.signs 32 0xa0434382a34242b1a0b143214296a1b4928394b0b4a0b4909460a3b8a85498b3a0b39083a53284b154b140b1b4a0b460b31084baa3b898b3a5b3a2b3a0b3a8b240b1b351b251b051)) = box21995_14_gram172_run0 := by decide +kernel

private def box21995_14_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram172_run0.bind (run row21995Orientation.signs 4 0xa0434382a34242b1))).map Grid.toRows)
private def box21995_14_gram172_run32 : Option (Grid 12) := box21995_14_gram172_run32Rows.map Grid.ofRows
private theorem box21995_14_gram172_run32_eq : (box21995_14_gram172_run0.bind (run row21995Orientation.signs 4 0xa0434382a34242b1)) = box21995_14_gram172_run32 := by decide +kernel

private theorem box21995_14_gram172_run : box21995_14_gram171_left.bind (run row21995Orientation.signs 36 0xa0434382a34242b1a0b143214296a1b4928394b0b4a0b4909460a3b8a85498b3a0b39083a53284b154b140b1b4a0b460b31084baa3b898b3a5b3a2b3a0b3a8b240b1b351b251b051) = box21995_14_gram172_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa0434382a34242b1a0b143214296a1b4928394b0b4a0b4909460a3b8a85498b3a0b39083a53284b154b140b1b4a0b460b31084baa3b898b3a5b3a2b3a0b3a8b240b1b351b251b051 box21995_14_gram172_run0_eq (box21995_14_gram172_run32_eq)

def box21995_14_gram172 : Tree 12 := .close 36 0xa0434382a34242b1a0b143214296a1b4928394b0b4a0b4909460a3b8a85498b3a0b39083a53284b154b140b1b4a0b460b31084baa3b898b3a5b3a2b3a0b3a8b240b1b351b251b051
private theorem box21995_14_gram172_checked : box21995_14_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram171_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram172_run (by decide +kernel)

private def box21995_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram171_right.bind (run row21995Orientation.signs 32 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460a3b8a85498b3a0b39083a53285b184b154b140b1b4a0b4909460b31084baa3b898b3a5b3a2b3a0b38153a8b2a34285b142b140b1b351b251b0514231b4a0b460))).map Grid.toRows)
private def box21995_14_gram173_run0 : Option (Grid 12) := box21995_14_gram173_run0Rows.map Grid.ofRows
private theorem box21995_14_gram173_run0_eq : (box21995_14_gram171_right.bind (run row21995Orientation.signs 32 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460a3b8a85498b3a0b39083a53285b184b154b140b1b4a0b4909460b31084baa3b898b3a5b3a2b3a0b38153a8b2a34285b142b140b1b351b251b0514231b4a0b460)) = box21995_14_gram173_run0 := by decide +kernel

private def box21995_14_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram173_run0.bind (run row21995Orientation.signs 22 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460))).map Grid.toRows)
private def box21995_14_gram173_run32 : Option (Grid 12) := box21995_14_gram173_run32Rows.map Grid.ofRows
private theorem box21995_14_gram173_run32_eq : (box21995_14_gram173_run0.bind (run row21995Orientation.signs 22 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460)) = box21995_14_gram173_run32 := by decide +kernel

private theorem box21995_14_gram173_run : box21995_14_gram171_right.bind (run row21995Orientation.signs 54 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460a3b8a85498b3a0b39083a53285b184b154b140b1b4a0b4909460b31084baa3b898b3a5b3a2b3a0b38153a8b2a34285b142b140b1b351b251b0514231b4a0b460) = box21995_14_gram173_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460a3b8a85498b3a0b39083a53285b184b154b140b1b4a0b4909460b31084baa3b898b3a5b3a2b3a0b38153a8b2a34285b142b140b1b351b251b0514231b4a0b460 box21995_14_gram173_run0_eq (box21995_14_gram173_run32_eq)

def box21995_14_gram173 : Tree 12 := .close 54 0x843242b1b4818241432184ba4296a8b194b0b4a0b4909460a1b8a1b4a0b39283908340b194b0b4a0b4909460a3b8a85498b3a0b39083a53285b184b154b140b1b4a0b4909460b31084baa3b898b3a5b3a2b3a0b38153a8b2a34285b142b140b1b351b251b0514231b4a0b460
private theorem box21995_14_gram173_checked : box21995_14_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram171_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram173_run (by decide +kernel)

def box21995_14_gram171 : Tree 12 := .split 50 0x40b14351b4a0b46054b140b18491b4a0b46040b1b4a0b46040b1b4a0b4608493815340b1435143b091b0b4a0b690b4609460a2b3a0b3908354b140b1b4a0b690a3b898b3a0b390838253b3103210a3b88053a8b2a3b2a0b280b1b351b251b05121505310 1 11 (90951561268147) box21995_14_gram172 box21995_14_gram173
private theorem box21995_14_gram171_checked : box21995_14_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram170_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram171_run box21995_14_gram171_left_eq box21995_14_gram171_right_eq box21995_14_gram172_checked box21995_14_gram173_checked

private def box21995_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram170_right.bind (run row21995Orientation.signs 32 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b38493928390838253815385b1a0b140b1439191b0b4a0b49094603210a3b8a1b8a1b598b3a5b3a0b380b3908381538053a8b2a0b280b140b1b3514351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram174_run0 : Option (Grid 12) := box21995_14_gram174_run0Rows.map Grid.ofRows
private theorem box21995_14_gram174_run0_eq : (box21995_14_gram170_right.bind (run row21995Orientation.signs 32 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b38493928390838253815385b1a0b140b1439191b0b4a0b49094603210a3b8a1b8a1b598b3a5b3a0b380b3908381538053a8b2a0b280b140b1b3514351b251b05121505310)) = box21995_14_gram174_run0 := by decide +kernel

private def box21995_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram174_run0.bind (run row21995Orientation.signs 32 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b384939283))).map Grid.toRows)
private def box21995_14_gram174_run32 : Option (Grid 12) := box21995_14_gram174_run32Rows.map Grid.ofRows
private theorem box21995_14_gram174_run32_eq : (box21995_14_gram174_run0.bind (run row21995Orientation.signs 32 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b384939283)) = box21995_14_gram174_run32 := by decide +kernel

private def box21995_14_gram174_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram174_run32.bind (run row21995Orientation.signs 17 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b490))).map Grid.toRows)
private def box21995_14_gram174_run64 : Option (Grid 12) := box21995_14_gram174_run64Rows.map Grid.ofRows
private theorem box21995_14_gram174_run64_eq : (box21995_14_gram174_run32.bind (run row21995Orientation.signs 17 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b490)) = box21995_14_gram174_run64 := by decide +kernel

private theorem box21995_14_gram174_run : box21995_14_gram170_right.bind (run row21995Orientation.signs 81 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b38493928390838253815385b1a0b140b1439191b0b4a0b49094603210a3b8a1b8a1b598b3a5b3a0b380b3908381538053a8b2a0b280b140b1b3514351b251b05121505310) = box21995_14_gram174_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b38493928390838253815385b1a0b140b1439191b0b4a0b49094603210a3b8a1b8a1b598b3a5b3a0b380b3908381538053a8b2a0b280b140b1b3514351b251b05121505310 box21995_14_gram174_run0_eq (run_from_eq row21995Orientation.signs 32 17 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b384939283 box21995_14_gram174_run32_eq (box21995_14_gram174_run64_eq))

def box21995_14_gram174 : Tree 12 := .close 81 0xb04242b140b1b481b261b621b690b490946084ba429661a440b1b48194a0a690b4909460a94084baa1b8a094908381538053a84285b184b142b1a0b140b194b0b4a0b490946084baa16440b161b0b4a0b690a690b49084909460a2b3a0b38493928390838253815385b1a0b140b1439191b0b4a0b49094603210a3b8a1b8a1b598b3a5b3a0b380b3908381538053a8b2a0b280b140b1b3514351b251b05121505310
private theorem box21995_14_gram174_checked : box21995_14_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram170_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram174_run (by decide +kernel)

def box21995_14_gram170 : Tree 12 := .split 10 0x85b154b1b460b690a3b898b3a8b2b351b251b051 0 5 (203958529519055) box21995_14_gram171 box21995_14_gram174
private theorem box21995_14_gram170_checked : box21995_14_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram166_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram170_run box21995_14_gram170_left_eq box21995_14_gram170_right_eq box21995_14_gram171_checked box21995_14_gram174_checked

def box21995_14_gram166 : Tree 12 := .split 4 0x2153325021505310 1 11 (88248378702519) box21995_14_gram167 box21995_14_gram170
theorem box21995_14_gram166_checked : box21995_14_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram166_run box21995_14_gram166_left_eq box21995_14_gram166_right_eq box21995_14_gram167_checked box21995_14_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

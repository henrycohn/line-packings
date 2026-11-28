module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram126_right.bind (run row5620Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5620_14_gram146_run0 : Option (Grid 12) := box5620_14_gram146_run0Rows.map Grid.ofRows
private theorem box5620_14_gram146_run0_eq : (box5620_14_gram126_right.bind (run row5620Orientation.signs 1 0x9073)) = box5620_14_gram146_run0 := by decide +kernel

private theorem box5620_14_gram146_run : box5620_14_gram126_right.bind (run row5620Orientation.signs 1 0x9073) = box5620_14_gram146_run0 :=
  box5620_14_gram146_run0_eq

private def box5620_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram146_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram146_left : Option (Grid 12) := box5620_14_gram146_leftRows.map Grid.ofRows
private theorem box5620_14_gram146_left_eq : splitChild? row5620Orientation.signs box5620_14_gram146_run0 0 0 3 9 (-149939572190111) false = box5620_14_gram146_left := by decide +kernel

private def box5620_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram146_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram146_right : Option (Grid 12) := box5620_14_gram146_rightRows.map Grid.ofRows
private theorem box5620_14_gram146_right_eq : splitChild? row5620Orientation.signs box5620_14_gram146_run0 0 0 3 9 (-149939572190111) true = box5620_14_gram146_right := by decide +kernel

private def box5620_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram146_left.bind (run row5620Orientation.signs 8 0xa1737163a0638031a3978396a693769390739063984381434391))).map Grid.toRows)
private def box5620_14_gram147_run0 : Option (Grid 12) := box5620_14_gram147_run0Rows.map Grid.ofRows
private theorem box5620_14_gram147_run0_eq : (box5620_14_gram146_left.bind (run row5620Orientation.signs 8 0xa1737163a0638031a3978396a693769390739063984381434391)) = box5620_14_gram147_run0 := by decide +kernel

private def box5620_14_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram147_run0.bind (run row5620Orientation.signs 5 0xa1737163a0638031a397))).map Grid.toRows)
private def box5620_14_gram147_run8 : Option (Grid 12) := box5620_14_gram147_run8Rows.map Grid.ofRows
private theorem box5620_14_gram147_run8_eq : (box5620_14_gram147_run0.bind (run row5620Orientation.signs 5 0xa1737163a0638031a397)) = box5620_14_gram147_run8 := by decide +kernel

private theorem box5620_14_gram147_run : box5620_14_gram146_left.bind (run row5620Orientation.signs 13 0xa1737163a0638031a3978396a693769390739063984381434391) = box5620_14_gram147_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0xa1737163a0638031a3978396a693769390739063984381434391 box5620_14_gram147_run0_eq (box5620_14_gram147_run8_eq)

private def box5620_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram147_run8 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5620_14_gram147_left : Option (Grid 12) := box5620_14_gram147_leftRows.map Grid.ofRows
private theorem box5620_14_gram147_left_eq : splitChild? row5620Orientation.signs box5620_14_gram147_run8 0 0 1 9 (45051599095779) false = box5620_14_gram147_left := by decide +kernel

private def box5620_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram147_run8 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5620_14_gram147_right : Option (Grid 12) := box5620_14_gram147_rightRows.map Grid.ofRows
private theorem box5620_14_gram147_right_eq : splitChild? row5620Orientation.signs box5620_14_gram147_run8 0 0 1 9 (45051599095779) true = box5620_14_gram147_right := by decide +kernel

private def box5620_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram147_left.bind (run row5620Orientation.signs 8 0xa29595a2a2919261729021903210a29595a2a29192612190a1977196a29595a2a29192612190))).map Grid.toRows)
private def box5620_14_gram148_run0 : Option (Grid 12) := box5620_14_gram148_run0Rows.map Grid.ofRows
private theorem box5620_14_gram148_run0_eq : (box5620_14_gram147_left.bind (run row5620Orientation.signs 8 0xa29595a2a2919261729021903210a29595a2a29192612190a1977196a29595a2a29192612190)) = box5620_14_gram148_run0 := by decide +kernel

private def box5620_14_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram148_run0.bind (run row5620Orientation.signs 8 0xa29595a2a2919261729021903210a29595a2a2919261))).map Grid.toRows)
private def box5620_14_gram148_run8 : Option (Grid 12) := box5620_14_gram148_run8Rows.map Grid.ofRows
private theorem box5620_14_gram148_run8_eq : (box5620_14_gram148_run0.bind (run row5620Orientation.signs 8 0xa29595a2a2919261729021903210a29595a2a2919261)) = box5620_14_gram148_run8 := by decide +kernel

private def box5620_14_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram148_run8.bind (run row5620Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5620_14_gram148_run16 : Option (Grid 12) := box5620_14_gram148_run16Rows.map Grid.ofRows
private theorem box5620_14_gram148_run16_eq : (box5620_14_gram148_run8.bind (run row5620Orientation.signs 3 0xa29595a2a291)) = box5620_14_gram148_run16 := by decide +kernel

private theorem box5620_14_gram148_run : box5620_14_gram147_left.bind (run row5620Orientation.signs 19 0xa29595a2a2919261729021903210a29595a2a29192612190a1977196a29595a2a29192612190) = box5620_14_gram148_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0xa29595a2a2919261729021903210a29595a2a29192612190a1977196a29595a2a29192612190 box5620_14_gram148_run0_eq (run_from_eq row5620Orientation.signs 8 3 0xa29595a2a2919261729021903210a29595a2a2919261 box5620_14_gram148_run8_eq (box5620_14_gram148_run16_eq))

private def box5620_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram148_run16 0 0 7 9 (-85200568347397) false).map Grid.toRows)
private def box5620_14_gram148_left : Option (Grid 12) := box5620_14_gram148_leftRows.map Grid.ofRows
private theorem box5620_14_gram148_left_eq : splitChild? row5620Orientation.signs box5620_14_gram148_run16 0 0 7 9 (-85200568347397) false = box5620_14_gram148_left := by decide +kernel

private def box5620_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram148_run16 0 0 7 9 (-85200568347397) true).map Grid.toRows)
private def box5620_14_gram148_right : Option (Grid 12) := box5620_14_gram148_rightRows.map Grid.ofRows
private theorem box5620_14_gram148_right_eq : splitChild? row5620Orientation.signs box5620_14_gram148_run16 0 0 7 9 (-85200568347397) true = box5620_14_gram148_right := by decide +kernel

private def box5620_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram148_left.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693))).map Grid.toRows)
private def box5620_14_gram149_run0 : Option (Grid 12) := box5620_14_gram149_run0Rows.map Grid.ofRows
private theorem box5620_14_gram149_run0_eq : (box5620_14_gram148_left.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693)) = box5620_14_gram149_run0 := by decide +kernel

private def box5620_14_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram149_run0.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062))).map Grid.toRows)
private def box5620_14_gram149_run8 : Option (Grid 12) := box5620_14_gram149_run8Rows.map Grid.ofRows
private theorem box5620_14_gram149_run8_eq : (box5620_14_gram149_run0.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062)) = box5620_14_gram149_run8 := by decide +kernel

private def box5620_14_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram149_run8.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a2))).map Grid.toRows)
private def box5620_14_gram149_run16 : Option (Grid 12) := box5620_14_gram149_run16Rows.map Grid.ofRows
private theorem box5620_14_gram149_run16_eq : (box5620_14_gram149_run8.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a2)) = box5620_14_gram149_run16 := by decide +kernel

private def box5620_14_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram149_run16.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a295))).map Grid.toRows)
private def box5620_14_gram149_run24 : Option (Grid 12) := box5620_14_gram149_run24Rows.map Grid.ofRows
private theorem box5620_14_gram149_run24_eq : (box5620_14_gram149_run16.bind (run row5620Orientation.signs 8 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a295)) = box5620_14_gram149_run24 := by decide +kernel

private def box5620_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram149_run24.bind (run row5620Orientation.signs 7 0x321032a72197927672a5a29595a2))).map Grid.toRows)
private def box5620_14_gram149_run32 : Option (Grid 12) := box5620_14_gram149_run32Rows.map Grid.ofRows
private theorem box5620_14_gram149_run32_eq : (box5620_14_gram149_run24.bind (run row5620Orientation.signs 7 0x321032a72197927672a5a29595a2)) = box5620_14_gram149_run32 := by decide +kernel

private theorem box5620_14_gram149_run : box5620_14_gram148_left.bind (run row5620Orientation.signs 39 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693) = box5620_14_gram149_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693 box5620_14_gram149_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062 box5620_14_gram149_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a2 box5620_14_gram149_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a295 box5620_14_gram149_run24_eq (box5620_14_gram149_run32_eq))))

def box5620_14_gram149 : Tree 12 := .close 39 0x321032a72197927672a5a29595a2926175909270213032a7a29772a5a29595a250a270927590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693
private theorem box5620_14_gram149_checked : box5620_14_gram149.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram148_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram149_run (by decide +kernel)

private def box5620_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram148_right.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7a697a397a1976197a097609771969073))).map Grid.toRows)
private def box5620_14_gram150_run0 : Option (Grid 12) := box5620_14_gram150_run0Rows.map Grid.ofRows
private theorem box5620_14_gram150_run0_eq : (box5620_14_gram148_right.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7a697a397a1976197a097609771969073)) = box5620_14_gram150_run0 := by decide +kernel

private def box5620_14_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram150_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7))).map Grid.toRows)
private def box5620_14_gram150_run8 : Option (Grid 12) := box5620_14_gram150_run8Rows.map Grid.ofRows
private theorem box5620_14_gram150_run8_eq : (box5620_14_gram150_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7)) = box5620_14_gram150_run8 := by decide +kernel

private def box5620_14_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram150_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a29192617590))).map Grid.toRows)
private def box5620_14_gram150_run16 : Option (Grid 12) := box5620_14_gram150_run16Rows.map Grid.ofRows
private theorem box5620_14_gram150_run16_eq : (box5620_14_gram150_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a2a29192617590)) = box5620_14_gram150_run16 := by decide +kernel

private def box5620_14_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram150_run16.bind (run row5620Orientation.signs 4 0x72a5a29595a27590))).map Grid.toRows)
private def box5620_14_gram150_run24 : Option (Grid 12) := box5620_14_gram150_run24Rows.map Grid.ofRows
private theorem box5620_14_gram150_run24_eq : (box5620_14_gram150_run16.bind (run row5620Orientation.signs 4 0x72a5a29595a27590)) = box5620_14_gram150_run24 := by decide +kernel

private theorem box5620_14_gram150_run : box5620_14_gram148_right.bind (run row5620Orientation.signs 28 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7a697a397a1976197a097609771969073) = box5620_14_gram150_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7a697a397a1976197a097609771969073 box5620_14_gram150_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7 box5620_14_gram150_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a29595a275909270a29772a595a250a2a29192617590 box5620_14_gram150_run16_eq (box5620_14_gram150_run24_eq)))

def box5620_14_gram150 : Tree 12 := .close 28 0x72a5a29595a275909270a29772a595a250a2a2919261759072902190a295a06395a25062a29165a7a697a397a1976197a097609771969073
private theorem box5620_14_gram150_checked : box5620_14_gram150.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram150_run (by decide +kernel)

def box5620_14_gram148 : Tree 12 := .split 19 0xa29595a2a2919261729021903210a29595a2a29192612190a1977196a29595a2a29192612190 7 9 (-85200568347397) box5620_14_gram149 box5620_14_gram150
private theorem box5620_14_gram148_checked : box5620_14_gram148.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram148_run box5620_14_gram148_left_eq box5620_14_gram148_right_eq box5620_14_gram149_checked box5620_14_gram150_checked

private def box5620_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram147_right.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b387839692868194806282919841813080628291219081948043439140919031))).map Grid.toRows)
private def box5620_14_gram151_run0 : Option (Grid 12) := box5620_14_gram151_run0Rows.map Grid.ofRows
private theorem box5620_14_gram151_run0_eq : (box5620_14_gram147_right.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b387839692868194806282919841813080628291219081948043439140919031)) = box5620_14_gram151_run0 := by decide +kernel

private def box5620_14_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run0.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b3878396928681948062829198418130))).map Grid.toRows)
private def box5620_14_gram151_run8 : Option (Grid 12) := box5620_14_gram151_run8Rows.map Grid.ofRows
private theorem box5620_14_gram151_run8_eq : (box5620_14_gram151_run0.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b3878396928681948062829198418130)) = box5620_14_gram151_run8 := by decide +kernel

private def box5620_14_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run8.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130))).map Grid.toRows)
private def box5620_14_gram151_run16 : Option (Grid 12) := box5620_14_gram151_run16Rows.map Grid.ofRows
private theorem box5620_14_gram151_run16_eq : (box5620_14_gram151_run8.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130)) = box5620_14_gram151_run16 := by decide +kernel

private def box5620_14_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run16.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984))).map Grid.toRows)
private def box5620_14_gram151_run24 : Option (Grid 12) := box5620_14_gram151_run24Rows.map Grid.ofRows
private theorem box5620_14_gram151_run24_eq : (box5620_14_gram151_run16.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984)) = box5620_14_gram151_run24 := by decide +kernel

private def box5620_14_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run24.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b192806282919841))).map Grid.toRows)
private def box5620_14_gram151_run32 : Option (Grid 12) := box5620_14_gram151_run32Rows.map Grid.ofRows
private theorem box5620_14_gram151_run32_eq : (box5620_14_gram151_run24.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b192806282919841)) = box5620_14_gram151_run32 := by decide +kernel

private def box5620_14_gram151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run32.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183))).map Grid.toRows)
private def box5620_14_gram151_run40 : Option (Grid 12) := box5620_14_gram151_run40Rows.map Grid.ofRows
private theorem box5620_14_gram151_run40_eq : (box5620_14_gram151_run32.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183)) = box5620_14_gram151_run40 := by decide +kernel

private def box5620_14_gram151_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run40.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291))).map Grid.toRows)
private def box5620_14_gram151_run48 : Option (Grid 12) := box5620_14_gram151_run48Rows.map Grid.ofRows
private theorem box5620_14_gram151_run48_eq : (box5620_14_gram151_run40.bind (run row5620Orientation.signs 8 0x80b7b097879687b3b043b0928062b2918291)) = box5620_14_gram151_run48 := by decide +kernel

private def box5620_14_gram151_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram151_run48.bind (run row5620Orientation.signs 1 0x80b7))).map Grid.toRows)
private def box5620_14_gram151_run56 : Option (Grid 12) := box5620_14_gram151_run56Rows.map Grid.ofRows
private theorem box5620_14_gram151_run56_eq : (box5620_14_gram151_run48.bind (run row5620Orientation.signs 1 0x80b7)) = box5620_14_gram151_run56 := by decide +kernel

private theorem box5620_14_gram151_run : box5620_14_gram147_right.bind (run row5620Orientation.signs 57 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b387839692868194806282919841813080628291219081948043439140919031) = box5620_14_gram151_run56 :=
  run_from_eq row5620Orientation.signs 8 49 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b387839692868194806282919841813080628291219081948043439140919031 box5620_14_gram151_run0_eq (run_from_eq row5620Orientation.signs 8 41 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b3878396928681948062829198418130 box5620_14_gram151_run8_eq (run_from_eq row5620Orientation.signs 8 33 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130 box5620_14_gram151_run16_eq (run_from_eq row5620Orientation.signs 8 25 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984 box5620_14_gram151_run24_eq (run_from_eq row5620Orientation.signs 8 17 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b192806282919841 box5620_14_gram151_run32_eq (run_from_eq row5620Orientation.signs 8 9 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183 box5620_14_gram151_run40_eq (run_from_eq row5620Orientation.signs 8 1 0x80b7b097879687b3b043b0928062b2918291 box5620_14_gram151_run48_eq (box5620_14_gram151_run56_eq)))))))

def box5620_14_gram151 : Tree 12 := .close 57 0x80b7b097879687b3b043b0928062b2918291b981984190412190813083969286b183b0834083b9738043b19280628291984121908130b3878796839692868194b984b483b183b97380628291984121908130b387839692868194806282919841813080628291219081948043439140919031
private theorem box5620_14_gram151_checked : box5620_14_gram151.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram151_run (by decide +kernel)

def box5620_14_gram147 : Tree 12 := .split 13 0xa1737163a0638031a3978396a693769390739063984381434391 1 9 (45051599095779) box5620_14_gram148 box5620_14_gram151
private theorem box5620_14_gram147_checked : box5620_14_gram147.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram146_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram147_run box5620_14_gram147_left_eq box5620_14_gram147_right_eq box5620_14_gram148_checked box5620_14_gram151_checked

private def box5620_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram146_right.bind (run row5620Orientation.signs 8 0x21303210a29595a22130a1737163a397329676939063))).map Grid.toRows)
private def box5620_14_gram152_run0 : Option (Grid 12) := box5620_14_gram152_run0Rows.map Grid.ofRows
private theorem box5620_14_gram152_run0_eq : (box5620_14_gram146_right.bind (run row5620Orientation.signs 8 0x21303210a29595a22130a1737163a397329676939063)) = box5620_14_gram152_run0 := by decide +kernel

private def box5620_14_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram152_run0.bind (run row5620Orientation.signs 3 0x21303210a295))).map Grid.toRows)
private def box5620_14_gram152_run8 : Option (Grid 12) := box5620_14_gram152_run8Rows.map Grid.ofRows
private theorem box5620_14_gram152_run8_eq : (box5620_14_gram152_run0.bind (run row5620Orientation.signs 3 0x21303210a295)) = box5620_14_gram152_run8 := by decide +kernel

private theorem box5620_14_gram152_run : box5620_14_gram146_right.bind (run row5620Orientation.signs 11 0x21303210a29595a22130a1737163a397329676939063) = box5620_14_gram152_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x21303210a29595a22130a1737163a397329676939063 box5620_14_gram152_run0_eq (box5620_14_gram152_run8_eq)

private def box5620_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram152_run8 0 0 1 9 (45051599095779) false).map Grid.toRows)
private def box5620_14_gram152_left : Option (Grid 12) := box5620_14_gram152_leftRows.map Grid.ofRows
private theorem box5620_14_gram152_left_eq : splitChild? row5620Orientation.signs box5620_14_gram152_run8 0 0 1 9 (45051599095779) false = box5620_14_gram152_left := by decide +kernel

private def box5620_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram152_run8 0 0 1 9 (45051599095779) true).map Grid.toRows)
private def box5620_14_gram152_right : Option (Grid 12) := box5620_14_gram152_rightRows.map Grid.ofRows
private theorem box5620_14_gram152_right_eq : splitChild? row5620Orientation.signs box5620_14_gram152_run8 0 0 1 9 (45051599095779) true = box5620_14_gram152_right := by decide +kernel

private def box5620_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram152_left.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a291926121903210a29595a2a291926190312190))).map Grid.toRows)
private def box5620_14_gram153_run0 : Option (Grid 12) := box5620_14_gram153_run0Rows.map Grid.ofRows
private theorem box5620_14_gram153_run0_eq : (box5620_14_gram152_left.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a291926121903210a29595a2a291926190312190)) = box5620_14_gram153_run0 := by decide +kernel

private def box5620_14_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run0.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a2919261))).map Grid.toRows)
private def box5620_14_gram153_run8 : Option (Grid 12) := box5620_14_gram153_run8Rows.map Grid.ofRows
private theorem box5620_14_gram153_run8_eq : (box5620_14_gram153_run0.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a2919261)) = box5620_14_gram153_run8 := by decide +kernel

private def box5620_14_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run8.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a291926175902190))).map Grid.toRows)
private def box5620_14_gram153_run16 : Option (Grid 12) := box5620_14_gram153_run16Rows.map Grid.ofRows
private theorem box5620_14_gram153_run16_eq : (box5620_14_gram153_run8.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a291926175902190)) = box5620_14_gram153_run16 := by decide +kernel

private def box5620_14_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run16.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a2957293))).map Grid.toRows)
private def box5620_14_gram153_run24 : Option (Grid 12) := box5620_14_gram153_run24Rows.map Grid.ofRows
private theorem box5620_14_gram153_run24_eq : (box5620_14_gram153_run16.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a2957293)) = box5620_14_gram153_run24 := by decide +kernel

private def box5620_14_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run24.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a291))).map Grid.toRows)
private def box5620_14_gram153_run32 : Option (Grid 12) := box5620_14_gram153_run32Rows.map Grid.ofRows
private theorem box5620_14_gram153_run32_eq : (box5620_14_gram153_run24.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a291)) = box5620_14_gram153_run32 := by decide +kernel

private def box5620_14_gram153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run32.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a197))).map Grid.toRows)
private def box5620_14_gram153_run40 : Option (Grid 12) := box5620_14_gram153_run40Rows.map Grid.ofRows
private theorem box5620_14_gram153_run40_eq : (box5620_14_gram153_run32.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a197)) = box5620_14_gram153_run40 := by decide +kernel

private def box5620_14_gram153_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run40.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072))).map Grid.toRows)
private def box5620_14_gram153_run48 : Option (Grid 12) := box5620_14_gram153_run48Rows.map Grid.ofRows
private theorem box5620_14_gram153_run48_eq : (box5620_14_gram153_run40.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072)) = box5620_14_gram153_run48 := by decide +kernel

private def box5620_14_gram153_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run48.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a291926175902130))).map Grid.toRows)
private def box5620_14_gram153_run56 : Option (Grid 12) := box5620_14_gram153_run56Rows.map Grid.ofRows
private theorem box5620_14_gram153_run56_eq : (box5620_14_gram153_run48.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a291926175902130)) = box5620_14_gram153_run56 := by decide +kernel

private def box5620_14_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run56.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a2))).map Grid.toRows)
private def box5620_14_gram153_run64 : Option (Grid 12) := box5620_14_gram153_run64Rows.map Grid.ofRows
private theorem box5620_14_gram153_run64_eq : (box5620_14_gram153_run56.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a2)) = box5620_14_gram153_run64 := by decide +kernel

private def box5620_14_gram153_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run64.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261))).map Grid.toRows)
private def box5620_14_gram153_run72 : Option (Grid 12) := box5620_14_gram153_run72Rows.map Grid.ofRows
private theorem box5620_14_gram153_run72_eq : (box5620_14_gram153_run64.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261)) = box5620_14_gram153_run72 := by decide +kernel

private def box5620_14_gram153_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run72.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a2957293))).map Grid.toRows)
private def box5620_14_gram153_run80 : Option (Grid 12) := box5620_14_gram153_run80Rows.map Grid.ofRows
private theorem box5620_14_gram153_run80_eq : (box5620_14_gram153_run72.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a2957293)) = box5620_14_gram153_run80 := by decide +kernel

private def box5620_14_gram153_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run80.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a291926175909270))).map Grid.toRows)
private def box5620_14_gram153_run88 : Option (Grid 12) := box5620_14_gram153_run88Rows.map Grid.ofRows
private theorem box5620_14_gram153_run88_eq : (box5620_14_gram153_run80.bind (run row5620Orientation.signs 8 0x209772a5a295a2939273907395a29732a291926175909270)) = box5620_14_gram153_run88 := by decide +kernel

private def box5620_14_gram153_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram153_run88.bind (run row5620Orientation.signs 4 0x209772a5a295a293))).map Grid.toRows)
private def box5620_14_gram153_run96 : Option (Grid 12) := box5620_14_gram153_run96Rows.map Grid.ofRows
private theorem box5620_14_gram153_run96_eq : (box5620_14_gram153_run88.bind (run row5620Orientation.signs 4 0x209772a5a295a293)) = box5620_14_gram153_run96 := by decide +kernel

private theorem box5620_14_gram153_run : box5620_14_gram152_left.bind (run row5620Orientation.signs 100 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a291926121903210a29595a2a291926190312190) = box5620_14_gram153_run96 :=
  run_from_eq row5620Orientation.signs 8 92 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a291926121903210a29595a2a291926190312190 box5620_14_gram153_run0_eq (run_from_eq row5620Orientation.signs 8 84 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a2919261 box5620_14_gram153_run8_eq (run_from_eq row5620Orientation.signs 8 76 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a291926175902190 box5620_14_gram153_run16_eq (run_from_eq row5620Orientation.signs 8 68 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a2957293 box5620_14_gram153_run24_eq (run_from_eq row5620Orientation.signs 8 60 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a291 box5620_14_gram153_run32_eq (run_from_eq row5620Orientation.signs 8 52 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a197 box5620_14_gram153_run40_eq (run_from_eq row5620Orientation.signs 8 44 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072 box5620_14_gram153_run48_eq (run_from_eq row5620Orientation.signs 8 36 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a291926175902130 box5620_14_gram153_run56_eq (run_from_eq row5620Orientation.signs 8 28 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a2 box5620_14_gram153_run64_eq (run_from_eq row5620Orientation.signs 8 20 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261 box5620_14_gram153_run72_eq (run_from_eq row5620Orientation.signs 8 12 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a2957293 box5620_14_gram153_run80_eq (run_from_eq row5620Orientation.signs 8 4 0x209772a5a295a2939273907395a29732a291926175909270 box5620_14_gram153_run88_eq (box5620_14_gram153_run96_eq))))))))))))

def box5620_14_gram153 : Tree 12 := .close 100 0x209772a5a295a2939273907395a29732a2919261759092706130213032103297a19772a5a295729395a271929072607250626032a2919261759021303210329772a5a295729395a26592907260725062a2919261759021303210329772a5a29595a2659290726072a291926170317590213032103297a19772a5a2957293719395a271925062a2919261759021903210329672a5a295729395a2659250626032a2919261759021903210a29595a2659250626032a291926121903210a29595a2a291926190312190
private theorem box5620_14_gram153_checked : box5620_14_gram153.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram152_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram153_run (by decide +kernel)

private theorem box5620_14_gram154_run : box5620_14_gram152_right.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram152_right :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram152_right

private def box5620_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram152_right 0 0 7 9 (-85200568347397) false).map Grid.toRows)
private def box5620_14_gram154_left : Option (Grid 12) := box5620_14_gram154_leftRows.map Grid.ofRows
private theorem box5620_14_gram154_left_eq : splitChild? row5620Orientation.signs box5620_14_gram152_right 0 0 7 9 (-85200568347397) false = box5620_14_gram154_left := by decide +kernel

private def box5620_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram152_right 0 0 7 9 (-85200568347397) true).map Grid.toRows)
private def box5620_14_gram154_right : Option (Grid 12) := box5620_14_gram154_rightRows.map Grid.ofRows
private theorem box5620_14_gram154_right_eq : splitChild? row5620Orientation.signs box5620_14_gram152_right 0 0 7 9 (-85200568347397) true = box5620_14_gram154_right := by decide +kernel

private def box5620_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram154_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a173a397))).map Grid.toRows)
private def box5620_14_gram155_run0 : Option (Grid 12) := box5620_14_gram155_run0Rows.map Grid.ofRows
private theorem box5620_14_gram155_run0_eq : (box5620_14_gram154_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a173a397)) = box5620_14_gram155_run0 := by decide +kernel

private def box5620_14_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram155_run0.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_14_gram155_run8 : Option (Grid 12) := box5620_14_gram155_run8Rows.map Grid.ofRows
private theorem box5620_14_gram155_run8_eq : (box5620_14_gram155_run0.bind (run row5620Orientation.signs 1 0xa295)) = box5620_14_gram155_run8 := by decide +kernel

private theorem box5620_14_gram155_run : box5620_14_gram154_left.bind (run row5620Orientation.signs 9 0xa29595a2a29595a2a29595a2a291a173a397) = box5620_14_gram155_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0xa29595a2a29595a2a29595a2a291a173a397 box5620_14_gram155_run0_eq (box5620_14_gram155_run8_eq)

private def box5620_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram155_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram155_left : Option (Grid 12) := box5620_14_gram155_leftRows.map Grid.ofRows
private theorem box5620_14_gram155_left_eq : splitChild? row5620Orientation.signs box5620_14_gram155_run8 0 0 3 9 (-140041263931378) false = box5620_14_gram155_left := by decide +kernel

private def box5620_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram155_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram155_right : Option (Grid 12) := box5620_14_gram155_rightRows.map Grid.ofRows
private theorem box5620_14_gram155_right_eq : splitChild? row5620Orientation.signs box5620_14_gram155_run8 0 0 3 9 (-140041263931378) true = box5620_14_gram155_right := by decide +kernel

private def box5620_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram155_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a25062219065a7a697a3977693a293609390739063))).map Grid.toRows)
private def box5620_14_gram156_run0 : Option (Grid 12) := box5620_14_gram156_run0Rows.map Grid.ofRows
private theorem box5620_14_gram156_run0_eq : (box5620_14_gram155_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a25062219065a7a697a3977693a293609390739063)) = box5620_14_gram156_run0 := by decide +kernel

private def box5620_14_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a250622190))).map Grid.toRows)
private def box5620_14_gram156_run8 : Option (Grid 12) := box5620_14_gram156_run8Rows.map Grid.ofRows
private theorem box5620_14_gram156_run8_eq : (box5620_14_gram156_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a250622190)) = box5620_14_gram156_run8 := by decide +kernel

private def box5620_14_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a2617590))).map Grid.toRows)
private def box5620_14_gram156_run16 : Option (Grid 12) := box5620_14_gram156_run16Rows.map Grid.ofRows
private theorem box5620_14_gram156_run16_eq : (box5620_14_gram156_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a2617590)) = box5620_14_gram156_run16 := by decide +kernel

private def box5620_14_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7))).map Grid.toRows)
private def box5620_14_gram156_run24 : Option (Grid 12) := box5620_14_gram156_run24Rows.map Grid.ofRows
private theorem box5620_14_gram156_run24_eq : (box5620_14_gram156_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7)) = box5620_14_gram156_run24 := by decide +kernel

private def box5620_14_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590))).map Grid.toRows)
private def box5620_14_gram156_run32 : Option (Grid 12) := box5620_14_gram156_run32Rows.map Grid.ofRows
private theorem box5620_14_gram156_run32_eq : (box5620_14_gram156_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590)) = box5620_14_gram156_run32 := by decide +kernel

private def box5620_14_gram156_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a26072506275902130))).map Grid.toRows)
private def box5620_14_gram156_run40 : Option (Grid 12) := box5620_14_gram156_run40Rows.map Grid.ofRows
private theorem box5620_14_gram156_run40_eq : (box5620_14_gram156_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a26072506275902130)) = box5620_14_gram156_run40 := by decide +kernel

private def box5620_14_gram156_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a2957293))).map Grid.toRows)
private def box5620_14_gram156_run48 : Option (Grid 12) := box5620_14_gram156_run48Rows.map Grid.ofRows
private theorem box5620_14_gram156_run48_eq : (box5620_14_gram156_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a0759092703210a2973297a097927672a5a2957293)) = box5620_14_gram156_run48 := by decide +kernel

private def box5620_14_gram156_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram156_run48.bind (run row5620Orientation.signs 6 0x72a5a295729395a075909270))).map Grid.toRows)
private def box5620_14_gram156_run56 : Option (Grid 12) := box5620_14_gram156_run56Rows.map Grid.ofRows
private theorem box5620_14_gram156_run56_eq : (box5620_14_gram156_run48.bind (run row5620Orientation.signs 6 0x72a5a295729395a075909270)) = box5620_14_gram156_run56 := by decide +kernel

private theorem box5620_14_gram156_run : box5620_14_gram155_left.bind (run row5620Orientation.signs 62 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a25062219065a7a697a3977693a293609390739063) = box5620_14_gram156_run56 :=
  run_from_eq row5620Orientation.signs 8 54 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a25062219065a7a697a3977693a293609390739063 box5620_14_gram156_run0_eq (run_from_eq row5620Orientation.signs 8 46 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a250622190 box5620_14_gram156_run8_eq (run_from_eq row5620Orientation.signs 8 38 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a2617590 box5620_14_gram156_run16_eq (run_from_eq row5620Orientation.signs 8 30 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7 box5620_14_gram156_run24_eq (run_from_eq row5620Orientation.signs 8 22 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590 box5620_14_gram156_run32_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a26072506275902130 box5620_14_gram156_run40_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295729395a0759092703210a2973297a097927672a5a2957293 box5620_14_gram156_run48_eq (box5620_14_gram156_run56_eq)))))))

def box5620_14_gram156 : Tree 12 := .close 62 0x72a5a295729395a0759092703210a2973297a097927672a5a29572937093a063906395a2607250627590213065a7a297329772a5a295729395a27590a297329772a5a29595a25062759065a7a29772a5a295729395a25062a26175903210a295a1736073716395a25062219065a7a697a3977693a293609390739063
private theorem box5620_14_gram156_checked : box5620_14_gram156.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram155_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram156_run (by decide +kernel)

private def box5620_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram155_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210a293213065a7a697a397329676939063))).map Grid.toRows)
private def box5620_14_gram157_run0 : Option (Grid 12) := box5620_14_gram157_run0Rows.map Grid.ofRows
private theorem box5620_14_gram157_run0_eq : (box5620_14_gram155_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210a293213065a7a697a397329676939063)) = box5620_14_gram157_run0 := by decide +kernel

private def box5620_14_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram157_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210))).map Grid.toRows)
private def box5620_14_gram157_run8 : Option (Grid 12) := box5620_14_gram157_run8Rows.map Grid.ofRows
private theorem box5620_14_gram157_run8_eq : (box5620_14_gram157_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210)) = box5620_14_gram157_run8 := by decide +kernel

private def box5620_14_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram157_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a2506260327590))).map Grid.toRows)
private def box5620_14_gram157_run16 : Option (Grid 12) := box5620_14_gram157_run16Rows.map Grid.ofRows
private theorem box5620_14_gram157_run16_eq : (box5620_14_gram157_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a2506260327590)) = box5620_14_gram157_run16 := by decide +kernel

private def box5620_14_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram157_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a2973297))).map Grid.toRows)
private def box5620_14_gram157_run24 : Option (Grid 12) := box5620_14_gram157_run24Rows.map Grid.ofRows
private theorem box5620_14_gram157_run24_eq : (box5620_14_gram157_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a595a250a275902130a2973297)) = box5620_14_gram157_run24 := by decide +kernel

private def box5620_14_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram157_run24.bind (run row5620Orientation.signs 7 0x72a5a295729395a275903210a297))).map Grid.toRows)
private def box5620_14_gram157_run32 : Option (Grid 12) := box5620_14_gram157_run32Rows.map Grid.ofRows
private theorem box5620_14_gram157_run32_eq : (box5620_14_gram157_run24.bind (run row5620Orientation.signs 7 0x72a5a295729395a275903210a297)) = box5620_14_gram157_run32 := by decide +kernel

private theorem box5620_14_gram157_run : box5620_14_gram155_right.bind (run row5620Orientation.signs 39 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210a293213065a7a697a397329676939063) = box5620_14_gram157_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210a293213065a7a697a397329676939063 box5620_14_gram157_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210 box5620_14_gram157_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a2506260327590 box5620_14_gram157_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a295729395a275903210a297329772a595a250a275902130a2973297 box5620_14_gram157_run24_eq (box5620_14_gram157_run32_eq))))

def box5620_14_gram157 : Tree 12 := .close 39 0x72a5a295729395a275903210a297329772a595a250a275902130a297329772a5a295a293729395a25062603275903210a295a06395a25062603221303210a293213065a7a697a397329676939063
private theorem box5620_14_gram157_checked : box5620_14_gram157.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram155_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram157_run (by decide +kernel)

def box5620_14_gram155 : Tree 12 := .split 9 0xa29595a2a29595a2a29595a2a291a173a397 3 9 (-140041263931378) box5620_14_gram156 box5620_14_gram157
private theorem box5620_14_gram155_checked : box5620_14_gram155.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram155_run box5620_14_gram155_left_eq box5620_14_gram155_right_eq box5620_14_gram156_checked box5620_14_gram157_checked

private def box5620_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram154_right.bind (run row5620Orientation.signs 6 0xa063506265a7a69760979073))).map Grid.toRows)
private def box5620_14_gram158_run0 : Option (Grid 12) := box5620_14_gram158_run0Rows.map Grid.ofRows
private theorem box5620_14_gram158_run0_eq : (box5620_14_gram154_right.bind (run row5620Orientation.signs 6 0xa063506265a7a69760979073)) = box5620_14_gram158_run0 := by decide +kernel

private theorem box5620_14_gram158_run : box5620_14_gram154_right.bind (run row5620Orientation.signs 6 0xa063506265a7a69760979073) = box5620_14_gram158_run0 :=
  box5620_14_gram158_run0_eq

private def box5620_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram158_run0 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram158_left : Option (Grid 12) := box5620_14_gram158_leftRows.map Grid.ofRows
private theorem box5620_14_gram158_left_eq : splitChild? row5620Orientation.signs box5620_14_gram158_run0 0 0 3 9 (-140041263931378) false = box5620_14_gram158_left := by decide +kernel

private def box5620_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram158_run0 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram158_right : Option (Grid 12) := box5620_14_gram158_rightRows.map Grid.ofRows
private theorem box5620_14_gram158_right_eq : splitChild? row5620Orientation.signs box5620_14_gram158_run0 0 0 3 9 (-140041263931378) true = box5620_14_gram158_right := by decide +kernel

private def box5620_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram158_left.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a097839681947693709360939073906398434391))).map Grid.toRows)
private def box5620_14_gram159_run0 : Option (Grid 12) := box5620_14_gram159_run0Rows.map Grid.ofRows
private theorem box5620_14_gram159_run0_eq : (box5620_14_gram158_left.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a097839681947693709360939073906398434391)) = box5620_14_gram159_run0 := by decide +kernel

private def box5620_14_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram159_run0.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a0978396))).map Grid.toRows)
private def box5620_14_gram159_run8 : Option (Grid 12) := box5620_14_gram159_run8Rows.map Grid.ofRows
private theorem box5620_14_gram159_run8_eq : (box5620_14_gram159_run0.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a0978396)) = box5620_14_gram159_run8 := by decide +kernel

private def box5620_14_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram159_run8.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a0638043806250628291429140918031))).map Grid.toRows)
private def box5620_14_gram159_run16 : Option (Grid 12) := box5620_14_gram159_run16Rows.map Grid.ofRows
private theorem box5620_14_gram159_run16_eq : (box5620_14_gram159_run8.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a0638043806250628291429140918031)) = box5620_14_gram159_run16 := by decide +kernel

private def box5620_14_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram159_run16.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163))).map Grid.toRows)
private def box5620_14_gram159_run24 : Option (Grid 12) := box5620_14_gram159_run24Rows.map Grid.ofRows
private theorem box5620_14_gram159_run24_eq : (box5620_14_gram159_run16.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163)) = box5620_14_gram159_run24 := by decide +kernel

private def box5620_14_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram159_run24.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7))).map Grid.toRows)
private def box5620_14_gram159_run32 : Option (Grid 12) := box5620_14_gram159_run32Rows.map Grid.ofRows
private theorem box5620_14_gram159_run32_eq : (box5620_14_gram159_run24.bind (run row5620Orientation.signs 8 0x83424291432192708230423021303210329772a5428375908230213032a7)) = box5620_14_gram159_run32 := by decide +kernel

private def box5620_14_gram159_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram159_run32.bind (run row5620Orientation.signs 7 0x8342429143219270823042302130))).map Grid.toRows)
private def box5620_14_gram159_run40 : Option (Grid 12) := box5620_14_gram159_run40Rows.map Grid.ofRows
private theorem box5620_14_gram159_run40_eq : (box5620_14_gram159_run32.bind (run row5620Orientation.signs 7 0x8342429143219270823042302130)) = box5620_14_gram159_run40 := by decide +kernel

private theorem box5620_14_gram159_run : box5620_14_gram158_left.bind (run row5620Orientation.signs 47 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a097839681947693709360939073906398434391) = box5620_14_gram159_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a097839681947693709360939073906398434391 box5620_14_gram159_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a0978396 box5620_14_gram159_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a0638043806250628291429140918031 box5620_14_gram159_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163 box5620_14_gram159_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x83424291432192708230423021303210329772a5428375908230213032a7 box5620_14_gram159_run32_eq (box5620_14_gram159_run40_eq)))))

def box5620_14_gram159 : Tree 12 := .close 47 0x83424291432192708230423021303210329772a5428375908230213032a7a29772a5a295a26195a07590a1737163a063804380625062829142914091803195a07290219065a7a697a397a097839681947693709360939073906398434391
private theorem box5620_14_gram159_checked : box5620_14_gram159.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram158_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram159_run (by decide +kernel)

private def box5620_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram158_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062213065a7a697a3973296769360939063))).map Grid.toRows)
private def box5620_14_gram160_run0 : Option (Grid 12) := box5620_14_gram160_run0Rows.map Grid.ofRows
private theorem box5620_14_gram160_run0_eq : (box5620_14_gram158_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062213065a7a697a3973296769360939063)) = box5620_14_gram160_run0 := by decide +kernel

private def box5620_14_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram160_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062))).map Grid.toRows)
private def box5620_14_gram160_run8 : Option (Grid 12) := box5620_14_gram160_run8Rows.map Grid.ofRows
private theorem box5620_14_gram160_run8_eq : (box5620_14_gram160_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062)) = box5620_14_gram160_run8 := by decide +kernel

private def box5620_14_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram160_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a07590))).map Grid.toRows)
private def box5620_14_gram160_run16 : Option (Grid 12) := box5620_14_gram160_run16Rows.map Grid.ofRows
private theorem box5620_14_gram160_run16_eq : (box5620_14_gram160_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a07590)) = box5620_14_gram160_run16 := by decide +kernel

private def box5620_14_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram160_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a27590))).map Grid.toRows)
private def box5620_14_gram160_run24 : Option (Grid 12) := box5620_14_gram160_run24Rows.map Grid.ofRows
private theorem box5620_14_gram160_run24_eq : (box5620_14_gram160_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a27590)) = box5620_14_gram160_run24 := by decide +kernel

private def box5620_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram160_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a2607250626032))).map Grid.toRows)
private def box5620_14_gram160_run32 : Option (Grid 12) := box5620_14_gram160_run32Rows.map Grid.ofRows
private theorem box5620_14_gram160_run32_eq : (box5620_14_gram160_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a075903210a063906395a2607250626032)) = box5620_14_gram160_run32 := by decide +kernel

private def box5620_14_gram160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram160_run32.bind (run row5620Orientation.signs 4 0x72a5a295729395a0))).map Grid.toRows)
private def box5620_14_gram160_run40 : Option (Grid 12) := box5620_14_gram160_run40Rows.map Grid.ofRows
private theorem box5620_14_gram160_run40_eq : (box5620_14_gram160_run32.bind (run row5620Orientation.signs 4 0x72a5a295729395a0)) = box5620_14_gram160_run40 := by decide +kernel

private theorem box5620_14_gram160_run : box5620_14_gram158_right.bind (run row5620Orientation.signs 44 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062213065a7a697a3973296769360939063) = box5620_14_gram160_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062213065a7a697a3973296769360939063 box5620_14_gram160_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062 box5620_14_gram160_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a07590 box5620_14_gram160_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a27590 box5620_14_gram160_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a295729395a075903210a063906395a2607250626032 box5620_14_gram160_run32_eq (box5620_14_gram160_run40_eq)))))

def box5620_14_gram160 : Tree 12 := .close 44 0x72a5a295729395a075903210a063906395a26072506260322130a297329772a5a295729395a275903210a29772a5a2957293a29195a0759021303210506295a0a1736073a0635062213065a7a697a3973296769360939063
private theorem box5620_14_gram160_checked : box5620_14_gram160.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram160_run (by decide +kernel)

def box5620_14_gram158 : Tree 12 := .split 6 0xa063506265a7a69760979073 3 9 (-140041263931378) box5620_14_gram159 box5620_14_gram160
private theorem box5620_14_gram158_checked : box5620_14_gram158.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram154_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram158_run box5620_14_gram158_left_eq box5620_14_gram158_right_eq box5620_14_gram159_checked box5620_14_gram160_checked

def box5620_14_gram154 : Tree 12 := .split 0 0x0 7 9 (-85200568347397) box5620_14_gram155 box5620_14_gram158
private theorem box5620_14_gram154_checked : box5620_14_gram154.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram152_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram154_run box5620_14_gram154_left_eq box5620_14_gram154_right_eq box5620_14_gram155_checked box5620_14_gram158_checked

def box5620_14_gram152 : Tree 12 := .split 11 0x21303210a29595a22130a1737163a397329676939063 1 9 (45051599095779) box5620_14_gram153 box5620_14_gram154
private theorem box5620_14_gram152_checked : box5620_14_gram152.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram152_run box5620_14_gram152_left_eq box5620_14_gram152_right_eq box5620_14_gram153_checked box5620_14_gram154_checked

def box5620_14_gram146 : Tree 12 := .split 1 0x9073 3 9 (-149939572190111) box5620_14_gram147 box5620_14_gram152
theorem box5620_14_gram146_checked : box5620_14_gram146.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram146_run box5620_14_gram146_left_eq box5620_14_gram146_right_eq box5620_14_gram147_checked box5620_14_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
